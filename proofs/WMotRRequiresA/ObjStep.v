(* ======================================================================= *)
(* ObjStep.v -- the objects step's REST ROW from the real loop body         *)
(* (GOAL 2 objects, W3, 2026-11-07).                                       *)
(*                                                                         *)
(* StepFree.step_row_f (one object's update keeps Pobjl and leaves          *)
(* the object in its ring) for the REAL update_objects_starting_at and     *)
(* update_objects_during_time_stop, whose loop body up to the cursor       *)
(* advance (ObjLoop.loop_pre) is, read off the generated AST (vm):         *)
(*   gCurrentObject = obj;                                    (GCO_ASG)    *)
(*   [time stop: unfrozen = ...; pure temps / branches]                    *)
(*   gCurrentObject->header.gfx.node.flags |= 1 << 5;        (FLG .. OR5)  *)
(*   cur_obj_update();                                        (CALL)       *)
(*   [time stop, frozen: flags &= ~(1 << 5)]                  (FLG .. AND5) *)
(* PROVED here: the gCurrentObject store (UnloadRows.gco_keep), the flag  *)
(* stores (ObjGfl.gfl_pc), the rings across both, and cur_obj_update      *)
(* itself through BhvStep.cou_real with INV := ObjInv.INVk (entry          *)
(* inv_entry, the row keeps ObjRows.rows_k, exit ObjExit.inv_exit), the    *)
(* ghost fact X := "the object is in its ring" (in_ring_tr: the links are  *)
(* off the VM cells, so the ghost's rings are the real memory's).          *)
(* What remains is cou_keeps: the keeps INV_k's dispatch loop reads       *)
(* (ObjRows.ghost_keeps at the ghost, ObjRows.rest_keeps at INV_k; the code *)
(* before and after the segment is PROVED: PreKeep, PostKeep), per         *)
(* slot k, its start VM state st0, the entry's nextblock and the ring the  *)
(* object runs in -- premises about Pobjl / INV_k memories only.           *)
(* TERRAIN (2026-11-08): the same walk generic in the ghost fact (rest_saX *)
(* / rest_tsX); with XT (ring + ter_abd, ter_post minus the counter) it    *)
(* gives StepFree.ter_row_f from cou_keeps_t and the counter row           *)
(* ter_ctr_row (census: TerCtrCensus).                                     *)
(* HSafeB_scr (the scripts are SafeB) is a section hypothesis here; the    *)
(* capstones discharge it from SafeB_syms_ok (d) (scr_safe below).         *)
(* ======================================================================= *)

From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor level_update mario behavior_script surface_load behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs Require SpawnBodies CensusV2 SpawnInit ActionValueFrame Taint.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing PollKeep ClearKeep BhvStep ObjFamily ObjLoop
  UnloadRows RenderAnim RenderKeep FpuFloor ObjSelf BhvKeep.
From SM64.Proofs.WMotRRequiresA Require ObjInv ObjExit ObjRows ObjGfl ObjFld ObjFldLo FieldWin FieldWinCensus.
From SM64.Proofs.WMotRRequiresA Require ObjAnchor NativeDone StoreKeeps HsKeep HbKeep LcdKeep TyPosKeep.
From SM64.Proofs.WMotRRequiresA Require ObjFlags RestKeep SpawnOw SpawnRow StepFree NvTab NativeVals GsfrKeep PreKeep PostKeep NativeBulk NativeSpawn NativeRunTab NativeOwn NativeOwn2 NativeObj TurnTab.
From SM64.Proofs.WMotRRequiresA Require CtrLoop CtrCall NoAActions.
From SM64.Proofs Require Generic.ClosedMem WMotRWorld.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := behavior_script.
Module RA := RenderAnim.
Module PK := PollKeep.
Module OF := ObjFlags.
Module CM := SM64.Proofs.Interp.CMem.

(* ---------------------------------------------------------------------- *)
(* 1. Statements that only set temps.                                      *)
(* ---------------------------------------------------------------------- *)
Fixpoint pure (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ => true
  | Ssequence a b => pure a && pure b
  | Sifthenelse _ a b => pure a && pure b
  | _ => false
  end.

Lemma pure_exec : forall ge e s le m t le' m' out, pure s = true ->
  exec_stmt function_entry2 ge e le m s t le' m' out -> m' = m /\ out = Out_normal.
Proof.
  intros ge e s. induction s; intros le m t le' m' out Hp H; cbn [pure] in Hp; try discriminate Hp.
  - inv H. auto.
  - apply RA.set_inv in H as (_ & _ & _ & -> & ->). auto.
  - apply andb_prop in Hp as (P1 & P2).
    apply RA.seq_inv in H as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)].
    + destruct (IHs1 _ _ _ _ _ _ P1 X1) as (-> & _). exact (IHs2 _ _ _ _ _ _ P2 X2).
    + destruct (IHs1 _ _ _ _ _ _ P1 X1) as (_ & E). exfalso. exact (Xn E).
  - apply andb_prop in Hp as (P1 & P2). inv H.
    match goal with X : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
      destruct b; [ exact (IHs1 _ _ _ _ _ _ P1 X) | exact (IHs2 _ _ _ _ _ _ P2 X) ] end.
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The loop bodies, read off the generated AST.                         *)
(* ---------------------------------------------------------------------- *)
Notation pObj := (tptr (Tstruct BS._Object noattr)).

Definition GCO_ASG : statement :=
  Sassign (Evar BS._gCurrentObject pObj)
    (Ecast (Etempvar OLP._firstObj (tptr (Tstruct OLP._ObjectNode noattr))) pObj).

Definition CALL : statement :=
  Scall None (Evar BS._cur_obj_update (Tfunction nil tvoid cc_default)) nil.

Definition FLG (ta tb tc : ident) (rhs : expr) : statement :=
  Ssequence (Sset ta (Evar BS._gCurrentObject pObj))
    (Ssequence (Sset tb (Evar BS._gCurrentObject pObj))
      (Ssequence (Sset tc (BhvStep.GFL tb)) (Sassign (BhvStep.GFL ta) rhs))).

Definition B5 : expr := Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 5) tint) tint.
Definition OR5 (tc : ident) : expr := Ebinop Oor (Etempvar tc tshort) B5 tint.
Definition AND5 (tc : ident) : expr := Ebinop Oand (Etempvar tc tshort) (Eunop Onotint B5 tint) tint.

Lemma sa_shape : ObjLoop.app_seq (ObjLoop.loop_pre OLP.f_update_objects_starting_at) Sskip
  = Ssequence GCO_ASG (Ssequence (FLG OLP._t'1 OLP._t'2 OLP._t'3 (OR5 OLP._t'3)) (Ssequence CALL Sskip)).
Proof. vm_compute. reflexivity. Qed.

Definition TSL : list statement := ObjLoop.loop_pre OLP.f_update_objects_during_time_stop.

Lemma ts_shape : ObjLoop.app_seq TSL Sskip
  = Ssequence GCO_ASG (Ssequence (nth 1 TSL Sskip) (Ssequence (nth 2 TSL Sskip)
      (Ssequence (Sifthenelse (Etempvar OLP._unfrozen tint)
                   (Ssequence (FLG OLP._t'6 OLP._t'7 OLP._t'8 (OR5 OLP._t'8)) CALL)
                   (FLG OLP._t'3 OLP._t'4 OLP._t'5 (AND5 OLP._t'5))) Sskip))).
Proof. vm_compute. reflexivity. Qed.

Lemma ts_pure : pure (nth 1 TSL Sskip) = true /\ pure (nth 2 TSL Sskip) = true.
Proof. split; vm_compute; reflexivity. Qed.

Notation dm_bcc := CtrCall.dm_bcc.
Notation dm_sb := CtrCall.dm_sb.
Lemma dm_cou : (prog_defmap BS.prog) ! BS._cur_obj_update = Some (Gfun (Internal BS.f_cur_obj_update)).
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 3. The rings read only the list links (96 / 100) and the list heads.   *)
(* ---------------------------------------------------------------------- *)
(* moved to BhvKeep (2026-12-24), which ObjRows reads *)
Definition rings_link := BhvKeep.rings_link.

Lemma free_link : forall m m' pool fl,
  (forall k, 0 <= k < OW.NSLOT ->
    OW.ld32 m' pool (k * OW.OSZ + OW.O_NEXT) = OW.ld32 m pool (k * OW.OSZ + OW.O_NEXT)) ->
  (forall z, OW.ld32 m' fl z = OW.ld32 m fl z) ->
  OW.free_list m' pool fl = OW.free_list m pool fl.
Proof.
  intros m m' pool fl Kp Kf. unfold OW.free_list. rewrite Kf.
  destruct (OW.ld32 m fl OW.O_NEXT) as [nx |]; [ | reflexivity ].
  generalize OW.WFUEL. intros n. revert nx. induction n as [| n IH]; intros cur; cbn [OW.free_from]; [ reflexivity | ].
  destruct (OW.veqb cur Vnullptr); [ reflexivity | ].
  destruct cur as [ | | | | | b o ]; try reflexivity.
  destruct (eq_block b pool); [ | reflexivity ].
  destruct (OW.slot_of (Ptrofs.unsigned o)) eqn:E; [ | reflexivity ].
  destruct (PK.slot_of_eq _ _ E) as (Eo & Hz). rewrite Eo, (Kp z Hz).
  destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
  rewrite IH. reflexivity.
Qed.

(* ring membership carries to a memory with the same rings and an object world *)
Lemma in_ring_tr : forall (G : genv) bm ls g m' hd v,
  ObjLoop.in_ring_l G bm ls g hd v -> OW.obj_w G bm m' ->
  (forall pool la, Genv.find_symbol G OLP._gObjectPool = Some pool ->
     Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m' pool la = OW.rings g pool la) ->
  ObjLoop.in_ring_l G bm ls m' hd v.
Proof.
  intros G bm ls g m' hd v ((pool & la & rs & i & k & (Sp & Sl & (fl & gol & gmo & sdp & gdi & fs & S3 & S4 & S5 & S6 & S7 & C))
                                & Hi & Ehd & Hk & Ev) & Hd) How R.
  destruct (ObjLoop.ow_at_of G bm m' How) as (pool' & la' & rs' & (Sp' & Sl' & (fl' & gol' & gmo' & sdp' & gdi' & fs' & S3' & S4' & S5' & S6' & S7' & C'))).
  rewrite Sp in Sp'. injection Sp' as <-. rewrite Sl in Sl'. injection Sl' as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R1. pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C') as R2.
  rewrite (R pool la Sp Sl), R1 in R2. injection R2 as <-.
  split; [ | exact Hd ].
  exists pool, la, rs, i, k. split; [ | exact (conj Hi (conj Ehd (conj Hk Ev))) ].
  split; [ exact Sp | split; [ exact Sl | ] ].
  exists fl', gol', gmo', sdp', gdi', fs'. exact (conj S3' (conj S4' (conj S5' (conj S6' (conj S7' C'))))).
Qed.

Lemma ld32_load : forall m b z, OW.ld32 m b z = Mem.load Mint32 m b z.
Proof. intros m b z. unfold OW.ld32. apply CM.load_eq. Qed.

(* ---------------------------------------------------------------------- *)
(* 3b. The terrain bookkeeping: ObjLoop.ter_post without the counter       *)
(*     (a) tail growth by budget-0 nodes, (b) the 11 / 9 budgets, (d) the  *)
(*     time-stop gate -- composable along the step's memories.             *)
(* ---------------------------------------------------------------------- *)
Definition ter_abd (G : genv) (m m' : mem) : Prop :=
  OW.tsa G m' = OW.tsa G m /\
  forall pool la rs rs', Genv.find_symbol G OLP._gObjectPool = Some pool ->
    Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings m pool la = Some rs -> OW.rings m' pool la = Some rs' ->
    (forall L, In L ObjLoop.ter_ls -> exists ext, nth L rs' [] = nth L rs [] ++ ext
                                    /\ Forall (fun k => OW.sdyn G pool m' k = 0) ext)
    /\ (forall k, In k (nth 11 rs []) \/ In k (nth 9 rs []) -> OW.sdyn G pool m' k = OW.sdyn G pool m k).

Lemma ter_abd_refl : forall G m, ter_abd G m m.
Proof.
  intros G m. split; [ reflexivity | ]. intros pool la rs rs' _ _ R R'. rewrite R in R'. injection R' as <-.
  split; [ intros L _; exists []; split; [ rewrite app_nil_r; reflexivity | constructor ] | intros k _; reflexivity ].
Qed.

Lemma ter_abd_same : forall G m m', OW.tsa G m' = OW.tsa G m ->
  (forall pool la, Genv.find_symbol G OLP._gObjectPool = Some pool ->
     Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m' pool la = OW.rings m pool la) ->
  (forall pool k, Genv.find_symbol G OLP._gObjectPool = Some pool -> OW.sdyn G pool m' k = OW.sdyn G pool m k) ->
  ter_abd G m m'.
Proof.
  intros G m m' T R D. split; [ exact T | ]. intros pool la rs rs' Sp Sl E E'.
  rewrite (R pool la Sp Sl), E in E'. injection E' as <-.
  split.
  - intros L _. exists []. split; [ rewrite app_nil_r; reflexivity | constructor ].
  - intros k _. exact (D pool k Sp).
Qed.

Lemma ter_ls_in : forall L (rs : list (list Z)) k, In L ObjLoop.ter_ls -> In k (nth L rs []) ->
  In k (nth 11 rs []) \/ In k (nth 9 rs []).
Proof.
  intros L rs k HL Hk. unfold ObjLoop.ter_ls in HL. cbn [In] in HL.
  destruct HL as [<- | [<- | []]]; [ left | right ]; exact Hk.
Qed.

Lemma ter_abd_tr : forall G m m1 m2, ter_abd G m m1 -> ter_abd G m1 m2 ->
  (forall pool la, Genv.find_symbol G OLP._gObjectPool = Some pool ->
     Genv.find_symbol G OLP._gObjectListArray = Some la -> exists rs1, OW.rings m1 pool la = Some rs1) ->
  ter_abd G m m2.
Proof.
  intros G m m1 m2 (T1 & A1) (T2 & A2) Hr. split; [ congruence | ].
  intros pool la rs rs2 Sp Sl R R2.
  destruct (Hr pool la Sp Sl) as (rs1 & R1).
  destruct (A1 pool la rs rs1 Sp Sl R R1) as (E1 & D1).
  destruct (A2 pool la rs1 rs2 Sp Sl R1 R2) as (E2 & D2).
  split.
  - intros L HL. destruct (E1 L HL) as (e1 & Q1 & F1). destruct (E2 L HL) as (e2 & Q2 & F2).
    exists (e1 ++ e2). split; [ rewrite Q2, Q1, app_assoc; reflexivity | ].
    apply Forall_app. split; [ | exact F2 ].
    rewrite Forall_forall in F1 |- *. intros k Hk.
    assert (Hk1 : In k (nth L rs1 [])) by (rewrite Q1; apply in_or_app; right; exact Hk).
    rewrite (D2 k (ter_ls_in L rs1 k HL Hk1)). exact (F1 k Hk).
  - intros k Hk.
    assert (Hk1 : In k (nth 11 rs1 []) \/ In k (nth 9 rs1 [])).
    { destruct Hk as [Hk | Hk].
      - left. destruct (E1 11%nat ltac:(unfold ObjLoop.ter_ls; cbn [In]; tauto)) as (e & Q & _).
        rewrite Q. apply in_or_app. left. exact Hk.
      - right. destruct (E1 9%nat ltac:(unfold ObjLoop.ter_ls; cbn [In]; tauto)) as (e & Q & _).
        rewrite Q. apply in_or_app. left. exact Hk. }
    rewrite (D2 k Hk1). exact (D1 k Hk).
Qed.

Lemma ter_post_of : forall G m m' v, ter_abd G m m' ->
  (forall pool k, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> v = OW.slot_v pool k ->
     OW.ctrv G m' <= OW.ctrv G m + OW.dyn G pool m k) ->
  ObjLoop.ter_post G m m' v.
Proof.
  intros G m m' v (T & A) C pool la rs rs' Sp Sl R R'.
  destruct (A pool la rs rs' Sp Sl R R') as (A1 & A2).
  exact (conj A1 (conj A2 (conj (fun k Hk Ev => C pool k Sp Hk Ev) T))).
Qed.

Lemma runs_ld : forall G pool m m' j x,
  OW.ld32 m' pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 m pool (j * OW.OSZ + OW.O_CMD) ->
  OW.runs G pool m' j x = OW.runs G pool m j x.
Proof. intros G pool m m' j x E. unfold OW.runs. rewrite E. reflexivity. Qed.

Lemma sdyn_runs : forall G pool m m' j, (forall x, OW.runs G pool m' j x = OW.runs G pool m j x) ->
  OW.sdyn G pool m' j = OW.sdyn G pool m j.
Proof. intros G pool m m' j E. unfold OW.sdyn. rewrite !E. reflexivity. Qed.

Lemma tsa_ld : forall (G : genv) m m', (forall b, Genv.find_symbol G surface_load._gTimeStopState = Some b ->
    Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0) -> OW.tsa G m' = OW.tsa G m.
Proof.
  intros G m m' H. unfold OW.tsa.
  destruct (Genv.find_symbol G surface_load._gTimeStopState) as [b|] eqn:E; [ rewrite (H b eq_refl) | ]; reflexivity.
Qed.

(* the budget of the slot whose VM state is st reads st's script *)
Notation runs_Vo := CtrCall.runs_Vo.

(* the family keeps the budget's scripts (ObjFamily.Qfam_id) *)
Lemma sdyn_Vo : forall lp pool k g m' st0 st', BhvStep.Vo lp pool (k * OW.OSZ) g st0 ->
  BhvStep.Vo lp pool (k * OW.OSZ) m' st' -> ObjFamily.Qfam (v_s st0) st' ->
  OW.sdyn (lp_ge lp) pool m' k = OW.sdyn (lp_ge lp) pool g k.
Proof.
  intros lp pool k g m' st0 st' V0 V1 HQ.
  assert (E : forall x, In x [OW.BOXS; OW.LIDS; OW.COINF] ->
            OW.runs (lp_ge lp) pool m' k x = OW.runs (lp_ge lp) pool g k x).
  { intros x Hx. apply eq_true_iff_eq. split; intros H.
    - apply (proj2 (runs_Vo lp pool k g st0 x V0)). apply (proj1 (ObjFamily.Qfam_id (v_s st0) st' x Hx HQ)).
      exact (proj1 (runs_Vo lp pool k m' st' x V1) H).
    - apply (proj2 (runs_Vo lp pool k m' st' x V1)). apply (proj2 (ObjFamily.Qfam_id (v_s st0) st' x Hx HQ)).
      exact (proj1 (runs_Vo lp pool k g st0 x V0) H). }
  unfold OW.sdyn.
  rewrite (E OW.BOXS (or_introl eq_refl)), (E OW.LIDS (or_intror (or_introl eq_refl))). reflexivity.
Qed.

(* slot k's VM state survives any change off its VM cells [460, 500) *)
Lemma vo_unch : forall lp pool oc m m1 st0, (List.length (v_k st0) <= 8)%nat ->
  Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) m m1 ->
  BhvStep.Vo lp pool oc m st0 -> BhvStep.Vo lp pool oc m1 st0.
Proof.
  intros lp pool oc m m1 st0 Hk0 U' HV.
  destruct HV as ((b & Hb & Hl) & Hsi & Hk).
  split; [ exists b; split; [ exact Hb | ] | split ].
  - refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U' _ Hl).
    intros i Hi. split; [ reflexivity | ]. cbn [size_chunk] in Hi. lia.
  - refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U' _ Hsi).
    intros i Hi. split; [ reflexivity | ]. cbn [size_chunk] in Hi. unfold OW.O_SIDX, OW.O_CMD in *. lia.
  - intros j f Hj. pose proof (Hk j f Hj) as Hf.
    assert (Hlt : (j < List.length (v_k st0))%nat) by (apply nth_error_Some; rewrite Hj; discriminate).
    assert (R : forall i, oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st0)) - 1 - Z.of_nat j) <= i
                < oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st0)) - 1 - Z.of_nat j) + size_chunk Mint32 ->
                pool = pool /\ oc + OW.O_CMD <= i < oc + OW.O_CMD + 40).
    { intros i Hi. split; [ reflexivity | ]. cbn [size_chunk] in Hi. unfold OW.O_STK, OW.O_CMD in *. lia. }
    destruct f as [s0 i0 |];
      [ destruct Hf as (b0 & Hb0 & Hl0); exists b0; split; [ exact Hb0 | ] | destruct Hf as (c & Hl0); exists c ];
      exact (Mem.load_unchanged_on _ _ _ _ _ _ _ U' R Hl0).
Qed.

(* THE COUNTER ROW (2026-11-08): the terrain step's surface counter grows by
   at most the object's budget -- clause (c) of ObjLoop.ter_post, alone.  A
   counter-only claim about the real update; the census behind it is
   TerCtrCensus (one load_object_collision_model per update per terrain
   script, none for the coin formation). *)
Definition ter_ctr_row (G : genv) (bm : block) (P : mem -> Prop) (f : function) : Prop :=
  forall hd v le m t le' m' out, P m -> ObjLoop.in_ring_l G bm ObjLoop.ter_ls m hd v -> ObjLoop.vbud G m v ->
    le ! OLP._firstObj = Some v -> le ! OLP._objList = Some hd ->
    exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out ->
    ActionValueFrame.action_sat Taint.not_tainted m' bm ->
    forall pool k, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> v = OW.slot_v pool k ->
      OW.ctrv G m' <= OW.ctrv G m + OW.dyn G pool m k.

(* ---------------------------------------------------------------------- *)
(* 4. The step.                                                            *)
(* ---------------------------------------------------------------------- *)
Section STEP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  (* LABELED (ObjExit): the scripts are SafeB *)
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  (* the globals the spawn tree reads are SafeB (SpawnRow.gs_safe, from
     SafeB_syms_ok, like HSafeB_scr) *)
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_syms : SpawnInit.SafeB_syms_ok lp SafeB.
  Lemma HSafeB_gs : forall x b, CensusV2.mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Proof. intros x b Hx Hs. exact (HSafeB_gsv x b (NvTab.gsv_ptr x (SpawnBodies.sb_gs_sub x Hx)) Hs). Qed.
  Notation MWF := (MWF_real lp bm bc oc0 SafeB).
  Notation Pobjl := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Notation Pc := (ClearKeep.Pc lp bm bc oc0 SafeB).
  Notation INV go pool oc bcc st0 nb0 X := (ObjInv.INVk lp bm bc oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation INVX go pool oc bcc st0 nb0 X := (ObjInv.INVxk lp bm bc oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation INVE go pool oc bcc st0 nb0 X := (ObjInv.INVe lp bm bc oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation INVO go pool oc bcc st0 nb0 X := (ObjInv.INVok lp bm bc oc0 SafeB go pool oc bcc st0 nb0 X).

  Lemma pc_of_P : forall m, Pobjl m -> Pc m.
  Proof. intros m (Hok & Hphi & HD & Hst & _ & How). exact (conj Hok (conj Hphi (conj HD (conj Hst How)))). Qed.
  Lemma P_of_pc : forall m, Pc m -> Pobjl m.
  Proof.
    intros m (Hok & Hphi & HD & Hst & How).
    exact (conj Hok (conj Hphi (conj HD (conj Hst (conj (RenderKeep.phiw_surf_apart lp bm _ m Hphi) How))))).
  Qed.

  Lemma SNE : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    id1 <> id2 -> b1 <> b2.
  Proof. intros id1 id2 b1 b2 H1 H2 Ne ->. apply Ne. eapply Genv.genv_vars_inj; eassumption. Qed.

  Lemma sym_valid_P : forall g id b, Pobjl g -> Genv.find_symbol G id = Some b -> Mem.valid_block g b.
  Proof.
    intros g id b (Hok & _) Hs. pose proof Hok as (_ & _ & HM).
    pose proof HM as ((_ & _ & _ & _ & _ & _ & _ & Hgn) & _).
    pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Mem.valid_block, Plt, Ple in *. lia.
  Qed.

  (* ---- the statements ---- *)
  Lemma x_gco : forall le m t le' m' out v, le ! OLP._firstObj = Some v -> (exists b o, v = Vptr b o) ->
    exec_stmt function_entry2 G empty_env le m GCO_ASG t le' m' out ->
    exists go, Genv.find_symbol G BS._gCurrentObject = Some go /\ Mem.store Mint32 m go 0 v = Some m'
      /\ le' = le /\ out = Out_normal.
  Proof.
    intros le m t le' m' out v Hv (b & o & ->) H. unfold GCO_ASG in H.
    apply RA.assign_inv in H as (b1 & o1 & bf & v2 & v3 & Hlv & Ev & Hc & Has & -> & ->).
    apply (RA.lv_gvar G empty_env m) in Hlv as (Hb & -> & ->); [ | apply PTree.gempty ].
    apply RA.ev_cast in Ev as (v0 & Ev0 & C0). apply RA.ev_temp in Ev0. rewrite Hv in Ev0. injection Ev0 as <-.
    cbn [typeof] in C0, Hc. rewrite BhvStep.cast_pp in C0. injection C0 as <-.
    rewrite BhvStep.cast_pp in Hc. injection Hc as <-.
    pose proof (RA.store_by_value _ pObj _ _ _ _ _ _ Mint32 eq_refl eq_refl Has) as Hs.
    rewrite Ptrofs.unsigned_zero in Hs. exists b1. auto.
  Qed.

  Lemma x_flg : forall go pool oc ta tb tc rhs le m t le' m' out,
    Genv.find_symbol G BhvStep.BS._gCurrentObject = Some go ->
    0 <= oc <= 145312 -> pool <> go -> tc <> ta -> typeof rhs = tint ->
    BhvStep.cur go pool oc m ->
    exec_stmt function_entry2 G empty_env le m (FLG ta tb tc rhs) t le' m' out ->
    exists i, Mem.store Mint16signed m pool (oc + 2) (Vint i) = Some m' /\ out = Out_normal.
  Proof.
    intros go pool oc ta tb tc rhs le m t le' m' out Hgo Hoc Hpg Hne Hty Hc H. unfold FLG in H.
    apply RA.seq_inv in H as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
      [ | exfalso; apply (BhvStep.ld_cur lp go pool oc Hgo) in X1 as (_ & _ & E); [ exact (Xn E) | exact Hc ] ].
    apply (BhvStep.ld_cur lp go pool oc Hgo) in X1 as (-> & -> & _); [ | exact Hc ].
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)];
      [ | exfalso; apply (BhvStep.ld_cur lp go pool oc Hgo) in X3 as (_ & _ & E); [ exact (Xn E) | exact Hc ] ].
    apply (BhvStep.ld_cur lp go pool oc Hgo) in X3 as (-> & -> & _); [ | exact Hc ].
    apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)];
      [ | exfalso; apply RA.set_inv in X5 as (_ & _ & _ & _ & E); exact (Xn E) ].
    apply RA.set_inv in X5 as (v3 & _ & -> & -> & _).
    apply RA.assign_inv in X6 as (b & o & bf & v2 & v & Hlv & _ & Hcst & Has & _ & ->).
    assert (Hta : (PTree.set tc v3 (PTree.set tb (Vptr pool (Ptrofs.repr oc))
                    (PTree.set ta (Vptr pool (Ptrofs.repr oc)) le))) ! ta = Some (Vptr pool (Ptrofs.repr oc))).
    { rewrite PTree.gso by (intros E; exact (Hne (eq_sym E))).
      destruct (peq ta tb) as [-> | Nab]; [ apply PTree.gss | ].
      rewrite PTree.gso by exact Nab. apply PTree.gss. }
    destruct (BhvStep.lv_gflags lp H12 go pool oc Hoc Hpg m _ ta b o bf Hta Hlv) as (-> & Ho & ->).
    pose proof (RA.store_by_value _ tshort _ _ _ _ _ _ Mint16signed eq_refl eq_refl Has) as Hs. rewrite Ho in Hs.
    unfold BhvStep.GFL in Hcst. cbn [typeof] in Hcst. rewrite Hty in Hcst.
    destruct v2; cbn in Hcst; try discriminate Hcst. injection Hcst as <-.
    eexists. split; [ exact Hs | reflexivity ].
  Qed.

  Lemma x_call : forall le m t le' m' out,
    exec_stmt function_entry2 G empty_env le m CALL t le' m' out ->
    (exists vr, eval_funcall function_entry2 G m (Internal BS.f_cur_obj_update) [] t m' vr) /\ out = Out_normal.
  Proof.
    intros le m t le' m' out H. unfold CALL in H.
    destruct (RA.call_inv G empty_env le m None _ nil t le' m' out H)
      as (tyargs & tyres & cconv & vf & vargs & fd & vres & _ & Ef & Eal & Hff & _ & Hev & _ & ->).
    inv Eal. split; [ | reflexivity ].
    inv Ef.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _, Hd : deref_loc _ _ _ _ _ _ |- _ =>
      apply (RA.lv_gvar G empty_env m) in Hl as (Hb & -> & ->); [ | apply PTree.gempty ];
      inv Hd; try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end) end.
    match goal with Hb : Genv.find_symbol _ _ = Some ?b |- _ =>
      rewrite (BhvStep.fun_bs lp H12 BS._cur_obj_update BS.f_cur_obj_update dm_cou b fd Hb Hff) in Hev end.
    exists vres. exact Hev.
  Qed.

  Ltac idne := let E := fresh "E" in intro E; vm_compute in E; discriminate E.

  (* ---- THE PREMISE: slot k's update keeps INV_k, with a ghost fact XF
     (non-terrain: XR, "slot k is in the ring of list head hd"; terrain: XT,
     XR plus the bookkeeping ter_abd from the step's start) ---- *)
  Definition XR (ls : list nat) (hd : val) (pool : block) (k : Z) : mem -> Prop :=
    fun g => ObjLoop.in_ring_l G bm ls g hd (OW.slot_v pool k).

  Definition cou_keeps_g (XF : val -> block -> Z -> mem -> Prop) : Prop :=
    forall go pool bcc sb hd k st0 nb0,
      Genv.find_symbol G BS._gCurrentObject = Some go -> Genv.find_symbol G OLP._gObjectPool = Some pool ->
      Genv.find_symbol G BS._gCurBhvCommand = Some bcc -> Genv.find_symbol G BS._gRandomSeed16 = Some sb ->
      0 <= k < OW.NSLOT -> In st0 vm_tab -> TurnTab.tn (v_s st0) = false ->
      ObjRows.rest_keeps lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 (XF hd pool k).


  (* the ghost fact carries from the ghost to the exit memory (cou_real's
     exit: unchanged off the slot's VM cells and the command cell) and
     across the loop's own stores *)
  Definition xf_cou (XF XO : val -> block -> Z -> mem -> Prop) : Prop :=
    forall pool bcc hd k st0 st' g m',
      Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G BS._gCurBhvCommand = Some bcc ->
      0 <= k < OW.NSLOT -> ObjFamily.Qfam (v_s st0) st' ->
      Pobjl g -> BhvStep.Vo lp pool (k * OW.OSZ) g st0 ->
      Mem.unchanged_on (BhvStep.Pfr pool (k * OW.OSZ) bcc) g m' ->
      Pobjl m' -> BhvStep.Vo lp pool (k * OW.OSZ) m' st' ->
      XF hd pool k g -> XO hd pool k m'.

  Definition xf_st (XF : val -> block -> Z -> mem -> Prop) : Prop :=
    forall pool hd k m m1, Genv.find_symbol G OLP._gObjectPool = Some pool -> Pobjl m -> Pobjl m1 ->
      (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m1 pool la = OW.rings m pool la) ->
      (forall j, OW.ld32 m1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 m pool (j * OW.OSZ + OW.O_CMD)) ->
      OW.tsa G m1 = OW.tsa G m -> StepFree.sfr G m m1 ->
      XF hd pool k m -> XF hd pool k m1.

  (* the ghost fact puts slot k in a ring (2026-11-09: ObjAnchor's re-anchor
     reads the slot's cannon pin) *)
  Definition xf_ring (XF : val -> block -> Z -> mem -> Prop) : Prop :=
    forall pool hd k g, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> XF hd pool k g ->
      forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs ->
      In k (concat rs).

  (* where gMarioPlatform's fact is carried (ClearKeep.PFlag: the terrain
     stage), the ghost fact puts slot k in ring 9 or 11 (2026-12-25, for
     the bulk natives: OW.ter_ok names what such a slot runs) *)
  Definition xf_ter (XF : val -> block -> Z -> mem -> Prop) : Prop :=
    ClearKeep.pflag = true ->
    forall pool hd k g, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> XF hd pool k g ->
      forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs ->
      exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs []).

  (* the ghost fact carries across a re-anchor (ObjAnchor): slot k from
     one family state to another, the other slots' commands, the rings and
     the time-stop state unchanged; s1 is past the cannon's prologue *)
  Definition xf_mix (XF : val -> block -> Z -> mem -> Prop) : Prop :=
    forall pool hd k s0 s1 m m1, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT ->
      ObjFamily.Qfam (v_s s0) s1 -> Pobjl m -> Pobjl m1 ->
      BhvStep.Vo lp pool (k * OW.OSZ) m s0 -> BhvStep.Vo lp pool (k * OW.OSZ) m1 s1 ->
      (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m1 pool la = OW.rings m pool la) ->
      (forall j, j <> k -> OW.ld32 m1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 m pool (j * OW.OSZ + OW.O_CMD)) ->
      OW.tsa G m1 = OW.tsa G m -> StepFree.sfr G m m1 -> v_s s1 = OW.CANS /\ (7 <= v_i s1 <= 8)%nat -> XF hd pool k m -> XF hd pool k m1.

  (* the ghost fact carries across a spawn (SpawnRow): one slot at a ring's
     tail, off the free list or evicted from ring 12 (SpawnRow.popped), running a script of no box and no lid *)
  Definition xf_spawn (XF : val -> block -> Z -> mem -> Prop) : Prop :=
    forall pool hd k, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT ->
      SpawnRow.xsp lp bm bc oc0 SafeB pool k (XF hd pool k).

  (* no surface names a slot outside ring 9 (nxq): a spawning native needs it *)
  Definition xf_nr9 (XF : val -> block -> Z -> mem -> Prop) : Prop :=
    forall pool hd k g, XF hd pool k g -> StepFree.nr9 G g.
  Lemma bulk_split : forall s i f, BhvStep.nsite_in NativeSweep.bulk_sites s i f = true ->
    BhvStep.nsite_in NativeSweep.idle_sites s i f = true \/ BhvStep.nsite_in (NativeSweep.spawn_sites ++ NativeSweep.own_sites ++ NativeSweep.own2_sites ++ NativeSweep.obj_sites) s i f = true.
  Proof using Type. intros s i f H. unfold NativeSweep.bulk_sites in H. rewrite NativeSweep.nsite_in_app in H. apply orb_prop in H. exact H. Qed.
  Lemma run_split : forall s i f, BhvStep.nsite_in (NativeSweep.spawn_sites ++ NativeSweep.own_sites ++ NativeSweep.own2_sites ++ NativeSweep.obj_sites) s i f = true ->
    BhvStep.nsite_in NativeSweep.spawn_sites s i f = true \/ BhvStep.nsite_in (NativeSweep.own_sites ++ NativeSweep.own2_sites ++ NativeSweep.obj_sites) s i f = true.
  Proof using Type. intros s i f H. rewrite NativeSweep.nsite_in_app in H. apply orb_prop in H. exact H. Qed.
  Lemma own_split : forall s i f, BhvStep.nsite_in (NativeSweep.own_sites ++ NativeSweep.own2_sites ++ NativeSweep.obj_sites) s i f = true ->
    BhvStep.nsite_in NativeSweep.own_sites s i f = true \/ BhvStep.nsite_in (NativeSweep.own2_sites ++ NativeSweep.obj_sites) s i f = true.
  Proof using Type. intros s i f H. rewrite NativeSweep.nsite_in_app in H. apply orb_prop in H. exact H. Qed.
  Lemma own2_split : forall s i f, BhvStep.nsite_in (NativeSweep.own2_sites ++ NativeSweep.obj_sites) s i f = true ->
    BhvStep.nsite_in NativeSweep.own2_sites s i f = true \/ BhvStep.nsite_in NativeSweep.obj_sites s i f = true.
  Proof using Type. intros s i f H. rewrite NativeSweep.nsite_in_app in H. apply orb_prop in H. exact H. Qed.

  Lemma rings_unch : forall pool bcc k g m' la, Genv.find_symbol G OLP._gObjectPool = Some pool ->
    Genv.find_symbol G BS._gCurBhvCommand = Some bcc -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    Pobjl g -> Mem.unchanged_on (BhvStep.Pfr pool (k * OW.OSZ) bcc) g m' ->
    OW.rings m' pool la = OW.rings g pool la.
  Proof.
    intros pool bcc k g m' la2 Hp Hbcc Sl2 Hg U.
    assert (Hbp : bcc <> pool) by (apply (SNE _ _ _ _ Hbcc Hp); idne).
    assert (Hpl2 : pool <> la2) by (apply (SNE _ _ _ _ Hp Sl2); idne).
    assert (Hbl2 : la2 <> bcc) by (apply (SNE _ _ _ _ Sl2 Hbcc); idne).
    pose proof (sym_valid_P g _ _ Hg Hp) as Vp. pose proof (sym_valid_P g _ _ Hg Sl2) as Vl.
    apply rings_link.
    - intros j Hj. rewrite !ld32_load.
      split; apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vp); intros z Hz; unfold BhvStep.Pfr;
        (split; [ exact (fun E => Hbp (eq_sym E)) | intros (_ & Hz') ]);
        unfold OW.O_PREV, OW.O_NEXT, OW.O_CMD, OW.O_STK, OW.OSZ, OW.NSLOT in *; cbn [size_chunk] in Hz; lia.
    - intros z. rewrite !ld32_load. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vl).
      intros z' _. unfold BhvStep.Pfr. split; [ exact Hbl2 | intros (E & _); exact (Hpl2 (eq_sym E)) ].
  Qed.

  Lemma rings_some : forall m pool la, Pobjl m -> Genv.find_symbol G OLP._gObjectPool = Some pool ->
    Genv.find_symbol G OLP._gObjectListArray = Some la -> exists rs, OW.rings m pool la = Some rs.
  Proof.
    intros m pool la HP Sp Sl.
    destruct (ObjLoop.ow_at_of G bm m (proj2 (proj2 (proj2 (proj2 (proj2 HP))))))
      as (pool' & la' & rs & (Sp' & Sl' & (fl & gol & gmo & sdp & gdi & fs & S3 & S4 & S5 & S6 & S7 & C))).
    rewrite Sp in Sp'. injection Sp' as <-. rewrite Sl in Sl'. injection Sl' as <-.
    exists rs. exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C).
  Qed.

  Lemma xr_tr : forall ls hd pool k m m1, XR ls hd pool k m -> Pobjl m1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m1 pool la = OW.rings m pool la) ->
    Genv.find_symbol G OLP._gObjectPool = Some pool -> XR ls hd pool k m1.
  Proof.
    intros ls hd pool k m m1 HX HP1 R Hp.
    apply (in_ring_tr G bm ls m m1 hd _ HX (proj2 (proj2 (proj2 (proj2 (proj2 HP1)))))).
    intros pool2 la Sp2 Sl. rewrite Hp in Sp2. injection Sp2 as <-. exact (R la Sl).
  Qed.

  Lemma xr_cou : forall ls, xf_cou (XR ls) (XR ls).
  Proof.
    intros ls pool bcc hd k st0 st' g m' Hp Hbcc _ _ Hg _ U HP' _ HXg.
    apply (in_ring_tr G bm ls g m' hd _ HXg (proj2 (proj2 (proj2 (proj2 (proj2 HP')))))).
    intros pool2 la2 Sp2 Sl2. rewrite Hp in Sp2. injection Sp2 as <-.
    exact (rings_unch pool bcc k g m' la2 Hp Hbcc Sl2 Hg U).
  Qed.

  Lemma xr_st : forall ls, xf_st (XR ls).
  Proof. intros ls pool hd k m m1 Hp _ HP1 R _ _ _ HX. exact (xr_tr ls hd pool k m m1 HX HP1 R Hp). Qed.

  Lemma xr_mix : forall ls, xf_mix (XR ls).
  Proof. intros ls pool hd k s0 s1 m m1 Hp _ _ _ HP1 _ _ R _ _ _ _ HX. exact (xr_tr ls hd pool k m m1 HX HP1 R Hp). Qed.

  (* ---- the terrain ghost fact: the ring, and the bookkeeping from m0 ---- *)
  Definition XT (ls : list nat) (m0 : mem) (hd : val) (pool : block) (k : Z) : mem -> Prop :=
    fun g => XR ls hd pool k g /\ ter_abd G m0 g.


  Lemma xt_st : forall ls m0, xf_st (XT ls m0).
  Proof.
    intros ls m0 pool hd k m m1 Hp HP HP1 R C T Sf (HX & A).
    split; [ exact (xr_st ls pool hd k m m1 Hp HP HP1 R C T Sf HX) | ].
    apply (ter_abd_tr G m0 m m1 A); [ | intros pool2 la Sp2 Sl; exact (rings_some m pool2 la HP Sp2 Sl) ].
    apply ter_abd_same; [ exact T | | ].
    - intros pool2 la Sp2 Sl. rewrite Hp in Sp2. injection Sp2 as <-. exact (R la Sl).
    - intros pool2 j Sp2. rewrite Hp in Sp2. injection Sp2 as <-.
      apply sdyn_runs. intros x. apply runs_ld. exact (C j).
  Qed.

  Lemma xt_mix : forall ls m0, xf_mix (XT ls m0).
  Proof.
    intros ls m0 pool hd k s0 s1 m m1 Hp Hk HQ HP HP1 V0 V1 R C T F Ps (HX & A).
    split; [ exact (xr_mix ls pool hd k s0 s1 m m1 Hp Hk HQ HP HP1 V0 V1 R C T F Ps HX) | ].
    apply (ter_abd_tr G m0 m m1 A); [ | intros pool2 la Sp2 Sl; exact (rings_some m pool2 la HP Sp2 Sl) ].
    apply ter_abd_same; [ exact T | | ].
    - intros pool2 la Sp2 Sl. rewrite Hp in Sp2. injection Sp2 as <-. exact (R la Sl).
    - intros pool2 j Sp2. rewrite Hp in Sp2. injection Sp2 as <-.
      destruct (Z.eq_dec j k) as [-> | Njk].
      + exact (sdyn_Vo lp pool k m m1 s0 s1 V0 V1 HQ).
      + apply sdyn_runs. intros x. apply runs_ld. exact (C j Njk).
  Qed.

  Lemma xt_cou : forall ls m0, xf_cou (XT ls m0) (XT ls m0).
  Proof.
    intros ls m0 pool bcc hd k st0 st' g m' Hp Hbcc Hk HQ Hg V0 U HP' V1 (HX & A).
    split; [ exact (xr_cou ls pool bcc hd k st0 st' g m' Hp Hbcc Hk HQ Hg V0 U HP' V1 HX) | ].
    assert (Hbp : bcc <> pool) by (apply (SNE _ _ _ _ Hbcc Hp); idne).
    apply (ter_abd_tr G m0 g m' A); [ | intros pool2 la Sp2 Sl; exact (rings_some g pool2 la Hg Sp2 Sl) ].
    apply ter_abd_same.
    - apply tsa_ld. intros b Sb.
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sym_valid_P g _ _ Hg Sb)).
      intros z _. unfold BhvStep.Pfr. split.
      + apply (SNE _ _ _ _ Sb Hbcc); idne.
      + intros (E & _). apply (SNE _ _ _ _ Sb Hp); [ idne | exact E ].
    - intros pool2 la Sp2 Sl. rewrite Hp in Sp2. injection Sp2 as <-.
      exact (rings_unch pool bcc k g m' la Hp Hbcc Sl Hg U).
    - intros pool2 j Sp2. rewrite Hp in Sp2. injection Sp2 as <-.
      destruct (Z.eq_dec j k) as [-> | Njk].
      + exact (sdyn_Vo lp pool k g m' st0 st' V0 V1 HQ).
      + apply sdyn_runs. intros x. apply runs_ld. rewrite !ld32_load.
        apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sym_valid_P g _ _ Hg Hp)).
        intros z Hz. unfold BhvStep.Pfr. split; [ exact (fun E => Hbp (eq_sym E)) | intros (_ & Hz') ].
        unfold OW.O_CMD, OW.O_STK, OW.OSZ in *. cbn [size_chunk] in Hz. lia.
  Qed.

  Lemma xr_ring : forall ls, xf_ring (XR ls).
  Proof.
    intros ls pool hd k g Hp Hk ((pool' & la' & rs' & i & k' & (Sp & Sl & (fl & gol & gmo & sdp & gdi & fs & S3 & S4 & S5 & S6 & S7 & C))
                       & Hi & _ & Hk' & Ev) & _) la rs Sl2 Hr.
    rewrite Hp in Sp. injection Sp as <-. rewrite Sl in Sl2. injection Sl2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr'. rewrite Hr in Hr'. injection Hr' as <-.
    assert (Hpl : pool <> la') by (apply (SNE _ _ _ _ Hp Sl); idne).
    assert (Ek : k' = k).
    { pose proof (ObjLoop.ring_k g pool la' rs i k' Hr Hi Hk') as Rk'.
      assert (Eo : Ptrofs.repr (k * OW.OSZ) = Ptrofs.repr (k' * OW.OSZ)) by (unfold OW.slot_v in Ev; congruence).
      assert (U1 : Ptrofs.unsigned (Ptrofs.repr (k * OW.OSZ)) = k * OW.OSZ)
        by (apply Ptrofs.unsigned_repr; rewrite BhvStep.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
      assert (U2 : Ptrofs.unsigned (Ptrofs.repr (k' * OW.OSZ)) = k' * OW.OSZ)
        by (apply Ptrofs.unsigned_repr; rewrite BhvStep.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
      rewrite Eo, U2 in U1. unfold OW.OSZ in U1. lia. }
    subst k'.
    destruct (proj1 (ObjRing.rings_iff pool g la' rs Hpl) Hr) as (Hlen & _).
    apply (UnloadRows.in_nth_concat rs i k); [ rewrite Hlen; exact Hi | exact Hk' ].
  Qed.

  (* the head names one ring: the walk's own list *)
  Lemma head_inj : forall la i j, (i < OW.NLIST)%nat -> (j < OW.NLIST)%nat ->
    ObjLoop.head_v la i = ObjLoop.head_v la j -> i = j.
  Proof.
    intros la i j Hi Hj E0.
    assert (E : Ptrofs.repr (Z.of_nat i * OW.NODESZ) = Ptrofs.repr (Z.of_nat j * OW.NODESZ)) by (unfold ObjLoop.head_v in E0; congruence).
    pose proof (f_equal Ptrofs.unsigned E) as E'. unfold OW.NLIST in Hi, Hj. unfold OW.NODESZ in E'.
    rewrite !Ptrofs.unsigned_repr in E' by (rewrite BhvStep.maxu; lia). lia.
  Qed.
  Lemma xr_ter : forall ls, (ClearKeep.pflag = true -> ls = ObjLoop.ter_ls) -> xf_ter (XR ls).
  Proof.
    intros ls T Pf pool hd k g Hp Hk ((pool' & la' & rs' & i & k' & (Sp & Sl & (fl & gol & gmo & sdp & gdi & fs & S3 & S4 & S5 & S6 & S7 & C))
                       & Hi & Ehd & Hk' & Ev) & (la1 & L & S1 & HL & Eh1)) la rs Sl2 Hr.
    rewrite Hp in Sp. injection Sp as <-. rewrite Sl in Sl2. injection Sl2 as <-. rewrite Sl in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr'. rewrite Hr in Hr'. injection Hr' as <-.
    assert (Ek : k' = k).
    { pose proof (ObjLoop.ring_k g pool la' rs i k' Hr Hi Hk') as Rk'.
      assert (Eo : Ptrofs.repr (k * OW.OSZ) = Ptrofs.repr (k' * OW.OSZ)) by (unfold OW.slot_v in Ev; congruence).
      assert (U1 : Ptrofs.unsigned (Ptrofs.repr (k * OW.OSZ)) = k * OW.OSZ)
        by (apply Ptrofs.unsigned_repr; rewrite BhvStep.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
      assert (U2 : Ptrofs.unsigned (Ptrofs.repr (k' * OW.OSZ)) = k' * OW.OSZ)
        by (apply Ptrofs.unsigned_repr; rewrite BhvStep.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
      rewrite Eo, U2 in U1. unfold OW.OSZ in U1. lia. }
    subst k'. rewrite (T Pf) in HL.
    assert (L9 : L = 11%nat \/ L = 9%nat) by (unfold ObjLoop.ter_ls in HL; cbn [In] in HL; destruct HL as [<- | [<- | []]]; tauto).
    assert (E : i = L) by (apply (head_inj la' i L Hi); [ unfold OW.NLIST; lia | congruence ]).
    exists i. split; [ lia | exact Hk' ].
  Qed.
  Lemma xt_ter : forall ls m0, (ClearKeep.pflag = true -> ls = ObjLoop.ter_ls) -> xf_ter (XT ls m0).
  Proof. intros ls m0 T Pf pool hd k g Hp Hk (HX & _). exact (xr_ter ls T Pf pool hd k g Hp Hk HX). Qed.

  Lemma xt_ring : forall ls m0, xf_ring (XT ls m0).
  Proof. intros ls m0 pool hd k g Hp Hk (HX & _). exact (xr_ring ls pool hd k g Hp Hk HX). Qed.

  (* ---- across a spawn: the object keeps its ring; the terrain rings
     grow by a slot with no surface budget ---- *)
  Lemma xr_spawn : forall ls, xf_spawn (XR ls).
  Proof.
    intros ls pool hd k Hp Hk g g1 kn i HP HP1 _ Hi Nkn HR _ _ _
      ((pool' & la & rs & i0 & k0 & (Sp & Sl & (fl & gol & gmo & sdp & gdi & fs & S3 & S4 & S5 & S6 & S7 & C)) & Hi0 & Ehd & Hk0 & Ev) & Hd).
    rewrite Hp in Sp. injection Sp as <-.
    destruct (HR la Sl) as (rs2 & rs3 & R1 & Pop & _ & R2).
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R. rewrite R1 in R. injection R as ->.
    assert (Hpl : pool <> la) by (apply (SNE _ _ _ _ Hp Sl); idne).
    destruct (proj1 (ObjRing.rings_iff pool g la rs Hpl) R1) as (Hlen & _).
    destruct (ObjLoop.ow_at_of G bm g1 (proj2 (proj2 (proj2 (proj2 (proj2 HP1)))))) as (pool2 & la2 & rs2 & (Sp2 & Sl2 & W2)).
    rewrite Hp in Sp2. injection Sp2 as <-. rewrite Sl in Sl2. injection Sl2 as <-.
    destruct W2 as (fl2 & gol2 & gmo2 & sdp2 & gdi2 & fs2 & T3 & T4 & T5 & T6 & T7 & C2).
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C2) as R3. rewrite R2 in R3. injection R3 as <-.
    assert (Nk0 : k0 <> kn).
    { intros ->. apply Nkn. pose proof (ObjLoop.ring_k g pool la rs i0 kn R1 Hi0 Hk0) as Rk0.
      apply (OW.slot_v_inj pool kn k Rk0 Hk). unfold OW.slot_v in *. congruence. }
    split; [ | exact Hd ]. exists pool, la, (ObjRing.upd rs3 i (nth i rs3 [] ++ [kn])), i0, k0.
    split; [ | split; [ exact Hi0 | split; [ exact Ehd | split; [ | exact Ev ] ] ] ].
    - split; [ exact Hp | split; [ exact Sl | ] ].
      exists fl2, gol2, gmo2, sdp2, gdi2, fs2. exact (conj T3 (conj T4 (conj T5 (conj T6 (conj T7 C2))))).
    - apply SpawnOw.in_nth_old; [ rewrite (SpawnRow.pop_len _ _ _ Pop), Hlen; exact Hi | exact (SpawnRow.pop_in _ _ _ _ _ Pop Hlen Nk0 Hk0) ].
  Qed.

  Lemma xt_spawn : forall ls m0, xf_spawn (XT ls m0).
  Proof.
    intros ls m0 pool hd k Hp Hk g g1 kn i HP HP1 T Hi Nkn HR Sd Sf Hj (HX & A).
    split; [ exact (xr_spawn ls pool hd k Hp Hk g g1 kn i HP HP1 T Hi Nkn HR Sd Sf Hj HX) | ].
    apply (ter_abd_tr G m0 g g1 A); [ | intros pool2 la Sp2 Sl; exact (rings_some g pool2 la HP Sp2 Sl) ].
    split; [ exact T | ]. intros pool2 la rs rs' Sp2 Sl E E'. rewrite Hp in Sp2. injection Sp2 as <-.
    destruct (HR la Sl) as (rs2 & rs3 & R1 & Pop & Nk & R2). rewrite R1 in E. injection E as ->. rewrite R2 in E'. injection E' as <-.
    assert (Hpl : pool <> la) by (apply (SNE _ _ _ _ Hp Sl); idne).
    destruct (proj1 (ObjRing.rings_iff pool g la rs Hpl) R1) as (Hlen & _).
    split.
    - intros L HL. assert (L12 : L <> 12%nat) by (unfold ObjLoop.ter_ls in HL; cbn [In] in HL; lia).
      rewrite <- (SpawnRow.pop_ne _ _ _ L Pop L12). destruct (Nat.eq_dec L i) as [-> | Ne].
      + exists [kn]. split; [ apply ObjRing.upd_nth_eq; rewrite (SpawnRow.pop_len _ _ _ Pop), Hlen; exact Hi | constructor; [ exact Sd | constructor ] ].
      + exists []. split; [ rewrite app_nil_r; apply ObjRing.upd_nth_ne; exact Ne | constructor ].
    - intros j Hin.
      assert (Hc : exists L, (L < OW.NLIST)%nat /\ L <> 12%nat /\ In j (nth L rs [])).
      { destruct Hin as [H | H]; [ exists 11%nat | exists 9%nat ]; (split; [ unfold OW.NLIST; lia | split; [ discriminate | exact H ] ]). }
      destruct Hc as (L & HL & L12 & HjL).
      pose proof (ObjLoop.ring_k g pool la rs L j R1 HL HjL) as Rj.
      assert (Ne : j <> kn).
      { intros ->. rewrite <- (SpawnRow.pop_ne _ _ _ L Pop L12) in HjL. exact (Nk (SpawnOw.in_nth_concat rs3 L kn HjL)). }
      apply sdyn_runs. intros x. apply runs_ld. exact (Hj j Rj Ne).
  Qed.

  (* ---- THE SURFACE FACT INSIDE THE STEP (2026-12-27) ----
     nxq: no surface names a slot outside ring 9, and in the terrain stage
     gMarioPlatform is NULL or in ring 9.  A premise of the step (from the
     lid clause), carried in the ghost for EVERY script, kept by every
     proved store (StepFree.sfr) and spawn, given back by every open native:
     true of the real game, since during the object stage surfaces are only
     added, and each names the running object of ring 9 (the box's and the
     lid's loads).
     FOUND 2026-12-27: without it sc_free and native_res_on at every site
     that spawns were FALSE (a freed lid's surfaces, a stale gMarioPlatform). *)
  Definition nxq (m : mem) : Prop := StepFree.nr9 G m /\ (ClearKeep.pflag = true -> StepFree.pl9 G m).
  Definition XN (XF : val -> block -> Z -> mem -> Prop) (hd : val) (pool : block) (k : Z) (g : mem) : Prop :=
    XF hd pool k g /\ nxq g.

  Lemma rings_ex : forall m, Pobjl m -> forall pool la, Genv.find_symbol G OLP._gObjectPool = Some pool ->
    Genv.find_symbol G OLP._gObjectListArray = Some la -> exists rs, OW.rings m pool la = Some rs.
  Proof.
    intros m HP pool la Sp Sl. destruct (rings_some m pool la HP Sp Sl) as (rs & R). exists rs. exact R.
  Qed.

  Lemma nxq_tr : forall m m1, Pobjl m1 -> StepFree.sfr G m m1 -> StepFree.r9k G m m1 -> nxq m -> nxq m1.
  Proof.
    intros m m1 HP1 F R (H1 & H2). split; [ exact (StepFree.nr9_sfr G m m1 F R H1) | ].
    intros Pf. exact (StepFree.pl9_sfr G m m1 F R (rings_ex m1 HP1) (H2 Pf)).
  Qed.

  Lemma r9_same : forall pool m m1, Genv.find_symbol G OLP._gObjectPool = Some pool ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m1 pool la = OW.rings m pool la) ->
    StepFree.r9k G m m1.
  Proof.
    intros pool m m1 Hp R pool' la rs1 Sp Sl R1. rewrite Hp in Sp. injection Sp as <-.
    exists rs1. split; [ rewrite <- (R la Sl); exact R1 | intros k H; exact H ].
  Qed.

  Lemma xn_cou : forall XF XO, xf_cou XF XO -> xf_cou (XN XF) XO.
  Proof.
    intros XF XO H pool bcc hd k st0 st' g m' Hp Hb Hk HQ Hg V0 U HP' V1 (HX & _).
    exact (H pool bcc hd k st0 st' g m' Hp Hb Hk HQ Hg V0 U HP' V1 HX).
  Qed.
  Lemma xn_nr9 : forall XF, xf_nr9 (XN XF).
  Proof. intros XF pool hd k g (_ & N & _). exact N. Qed.
  Lemma xn_st : forall XF, xf_st XF -> xf_st (XN XF).
  Proof.
    intros XF H pool hd k m m1 Hp HP HP1 R C T F (HX & N). split; [ exact (H pool hd k m m1 Hp HP HP1 R C T F HX) | ].
    exact (nxq_tr m m1 HP1 F (r9_same pool m m1 Hp R) N).
  Qed.
  Lemma xn_ring : forall XF, xf_ring XF -> xf_ring (XN XF).
  Proof. intros XF H pool hd k g Hp Hk (HX & _). exact (H pool hd k g Hp Hk HX). Qed.
  Lemma xn_ter : forall XF, xf_ter XF -> xf_ter (XN XF).
  Proof. intros XF H Pf pool hd k g Hp Hk (HX & _). exact (H Pf pool hd k g Hp Hk HX). Qed.
  Lemma xn_mix : forall XF, xf_mix XF -> xf_mix (XN XF).
  Proof.
    intros XF H pool hd k s0 s1 m m1 Hp Hk HQ HP HP1 V0 V1 R C T F Ps (HX & N).
    split; [ exact (H pool hd k s0 s1 m m1 Hp Hk HQ HP HP1 V0 V1 R C T F Ps HX) | ].
    exact (nxq_tr m m1 HP1 F (r9_same pool m m1 Hp R) N).
  Qed.
  Lemma xn_spawn : forall XF, xf_spawn XF -> xf_spawn (XN XF).
  Proof.
    intros XF H pool hd k Hp Hk g g1 kn i HP HP1 T Hi Nkn HR Sd F Hj (HX & N).
    split; [ exact (H pool hd k Hp Hk g g1 kn i HP HP1 T Hi Nkn HR Sd F Hj HX) | ].
    refine (nxq_tr g g1 HP1 F _ N).
    intros pool' la rs1 Sp Sl R1. rewrite Hp in Sp. injection Sp as <-.
    destruct (HR la Sl) as (rs & rs0 & R0 & Pop & _ & R2). rewrite R2 in R1. injection R1 as <-.
    exists rs. split; [ exact R0 | ]. intros x Hx.
    rewrite <- (SpawnRow.pop_ne _ _ _ 9%nat Pop ltac:(discriminate)) in Hx.
    destruct (Nat.eq_dec 9 i) as [<- | Ne].
    - destruct (Nat.lt_ge_cases 9 (List.length rs0)) as [L | L].
      + rewrite ObjRing.upd_nth_eq by exact L. apply in_or_app. left. exact Hx.
      + rewrite nth_overflow in Hx by exact L. destruct Hx.
    - rewrite ObjRing.upd_nth_ne by exact Ne. exact Hx.
  Qed.

  (* PROVED (2026-12-27), so no longer asked: what a script's SPAWN_CHILD needs
     of the free slot k (it was the row sc_rest, FALSE on phantom states).  No
     listed surface names k: nxq, with the partitions' bound from obj_w
     (OW.part_bd).  k is not the pole / cannon Mario is on: obj_w says that one
     is listed (SpawnOw.free_used).  Red coin #2's parent: no clause reads it. *)

  (* the states a SPAWN_CHILD is at, computed *)
  Definition kid_chk (live : list ident) (tab : list vst) : bool :=
    forallb (fun st => negb (existsb (Pos.eqb (v_s st)) live) || negb (opc st =? 28)
                       || Pos.eqb (v_s st) ObjFamily.MISTS || (Pos.eqb (v_s st) OW.CANS && Nat.leb (v_i st) 6)) tab.
  Lemma kid_chk_ok : kid_chk OW.live_bhvs vm_tab = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma kid_st : forall live tab, kid_chk live tab = true -> forall st w, In st tab -> In (v_s st) live ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 28 -> v_s st = ObjFamily.MISTS \/ ObjInv.inP st.
  Proof.
    intros live tab A st w Hst Hl Hw Ho. pose proof (proj1 (forallb_forall _ _) A st Hst) as B. cbv beta in B.
    assert (T : existsb (Pos.eqb (v_s st)) live = true)
      by (apply existsb_exists; exists (v_s st); split; [ exact Hl | apply Pos.eqb_refl ]).
    unfold opc, w0 in B. rewrite Hw, Ho, T in B. cbn [negb orb Z.eqb Pos.eqb] in B.
    apply orb_prop in B as [B | B]; [ left; exact (proj1 (Pos.eqb_eq _ _) B) | right ].
    apply andb_prop in B as [B1 B2]. exact (conj (proj1 (Pos.eqb_eq _ _) B1) (proj1 (Nat.leb_le _ _) B2)).
  Qed.

  (* THE ROW of slot k's update: the open natives keep INV_k.  Asked only
     where the slot's script st0 is none of TurnTab.tn_list: the turn scripts
     have a row for their whole update (TurnRow), the never scripts none *)
  Definition cou_row (XF : val -> block -> Z -> mem -> Prop) : Prop :=
    forall go pool bcc sb hd k st0 nb0,
      Genv.find_symbol G BS._gCurrentObject = Some go -> Genv.find_symbol G OLP._gObjectPool = Some pool ->
      Genv.find_symbol G BS._gCurBhvCommand = Some bcc -> Genv.find_symbol G BS._gRandomSeed16 = Some sb ->
      0 <= k < OW.NSLOT -> In st0 vm_tab -> TurnTab.tn (v_s st0) = false ->
      BhvStep.native_res_on lp pool (k * OW.OSZ) bcc (INV go pool (k * OW.OSZ) bcc st0 nb0 (XN XF hd pool k))
        (ObjInv.Qk st0) TurnTab.row_sites.
  Definition cou_keeps (ls : list nat) : Prop := cou_row (XR ls).
  Definition cou_keeps_t (ls : list nat) : Prop := forall m0, cou_row (XT ls m0).

  (* no call is left, so the row holds *)
  Lemma sites_nil : TurnTab.row_sites = [].
  Proof. vm_compute. reflexivity. Qed.
  Lemma cou_none : forall XF, cou_row XF.
  Proof.
    intros XF go pool bcc sb hd k st0 nb0 _ _ _ _ _ _ _. rewrite sites_nil. intros m st w fid bfn fd t m1 vres N. discriminate N.
  Qed.

  Lemma row_g : forall XF, cou_row XF -> cou_keeps_g (XN XF).
  Proof.
    intros XF K go pool bcc sb hd k st0 nb0 Hgo Hp Hbcc Hsb Hk Hst0 Nt.
    split; [ exact (K go pool bcc sb hd k st0 nb0 Hgo Hp Hbcc Hsb Hk Hst0 Nt) | ].
    intros m st w fl j fs' HI Hst HQ Hw Ho Sf Hfr la rs Sl R. unfold SpawnOw.fresh.
    destruct HI as (_ & _ & HP0 & _ & g & HG & _ & U & _).
    pose proof (kid_st _ _ kid_chk_ok st w Hst (ObjFamily.Qfam_live _ _ HQ) Hw Ho) as Kd.
    assert (HGo : ObjInv.GPo lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XN XF hd pool k) g).
    { destruct HG as [(_ & HG) | [((E & _) & _) | [(_ & E & _) | [(_ & (E & I8 & _) & _) | (_ & E & I14 & _)]]]]; [ exact HG | exfalso .. ].
      - destruct Kd as [D | (D & _)]; rewrite D in E; vm_compute in E; discriminate E.
      - subst st. destruct Kd as [D | (_ & D)]; [ vm_compute in D; discriminate D | cbn in D; lia ].
      - destruct Kd as [D | (_ & D)]; [ rewrite D in E; vm_compute in E; discriminate E | lia ].
      - destruct Kd as [D | (_ & D)]; [ rewrite D in E; vm_compute in E; discriminate E | lia ]. }
    destruct HGo as (HPg & HVg & (_ & Nx)).
    destruct Nx as (Nr & _).
    exact (NativeSpawn.fresh_of lp bm bc oc0 SafeB pool bcc k Hp Hbcc g m la fl rs j fs' HPg Nr U Sl Sf R Hfr).
  Qed.

  (* ---- the ghost keeps PROVED here: an s16 store into slot k's
     graph-node flags (@2: BILLBOARD, DISABLE_RENDERING) keeps the ghost
     (ObjGfl.gfl_pc; the VM cells, the rings, the budgets, the gate) ---- *)
  Lemma gfl_g : forall XF, xf_st XF -> forall pool hd k st0 m m1 i,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> (List.length (v_k st0) <= 8)%nat ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store Mint16signed m pool (k * OW.OSZ + 2) (Vint i) = Some m1 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros XF Hxs pool hd k st0 m m1 i Hp Hk Hd (HP & HV & HX) S.
    assert (Hz : k * OW.OSZ + 2 <= k * OW.OSZ + 2 /\ k * OW.OSZ + 2 + size_chunk Mint16signed <= k * OW.OSZ + 4)
      by (cbn [size_chunk]; lia).
    pose proof (P_of_pc _ (ObjGfl.gfl_pc lp bm Hbm_sym bc oc0 SafeB Hbc_sym pool k Hp m m1 Mint16signed _ i
                             (pc_of_P _ HP) Hz S)) as HP1.
    split; [ exact HP1 | split ].
    - apply (vo_unch lp pool (k * OW.OSZ) m m1 st0 Hd); [ | exact HV ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros z Hz' (_ & Hz2).
      unfold OW.O_CMD in Hz2. cbn [size_chunk] in Hz'. lia.
    - apply (Hxs pool hd k m m1 Hp HP HP1); [ | | | | exact HX ].
      + intros la Sl. apply (ObjGfl.gfl_rings pool k m m1 Mint16signed _ i Hz S la). apply (SNE _ _ _ _ Sl Hp); idne.
      + intros j. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). right.
        unfold OW.OSZ, OW.O_CMD. cbn [size_chunk]. lia.
      + apply tsa_ld. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. apply (SNE _ _ _ _ Sb Hp); idne.
      + exact (StepFree.sfr_store lp bm m m1 _ _ pool _ _ (proj1 (proj2 HP)) Hp eq_refl S).
  Qed.

  Lemma bb_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.bb_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 m st w old m1 HG _ _ _ _ _ S.
    exact (gfl_g XF Hxs pool hd k st0 m m1 _ Hp Hk (PK.vm_depth st0 H0) HG S).
  Qed.

  Lemma dr_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.dr_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 m st w old m1 HG _ _ _ _ _ S.
    exact (gfl_g XF Hxs pool hd k st0 m m1 _ Hp Hk (PK.vm_depth st0 H0) HG S).
  Qed.

  (* ---- DEACTIVATE (M17, StoreKeeps): activeFlags := 0 at slot k keeps
     the ghost.  The clauses reading activeFlags name a slot running
     bhvMario / bhvRedCoin / bhvHiddenRedCoinStar (Mario ACTIVE, coin #2
     ACTIVE, the hidden star ACTIVE) or only drop (the red-coin count);
     slot k runs none of the three: no state of those scripts is at a
     DEACTIVATE word (StoreKeeps.deact_ne, computed), and st's family
     keeps them (Qfam_tab) ---- *)
  Lemma deact_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.deact_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 m st w m1 (HP & HV & HX) Hst HQ Hw Ho S.
    pose proof (StoreKeeps.deact_ne st w Hst Hw Ho) as N.
    assert (R : forall x, In x OW.tab_scripts -> In x StoreKeeps.act_scr ->
                  OW.runs G pool m k x = false).
    { intros x Ht Hx. destruct (OW.runs G pool m k x) eqn:E; [ exfalso | reflexivity ].
      apply (proj1 (runs_Vo lp pool k m st0 x HV)) in E.
      apply (proj2 (ObjFamily.Qfam_tab (v_s st0) st x Ht HQ)) in E.
      apply N. rewrite E. exact Hx. }
    assert (Rpc : forall x, In x [OW.POLES; OW.CANS] -> OW.runs G pool m k x = false).
    { intros x Hx. destruct (OW.runs G pool m k x) eqn:E; [ exfalso | reflexivity ].
      apply (proj1 (runs_Vo lp pool k m st0 x HV)) in E.
      assert (Hi : In x [OW.POLES; OW.CANS; OW.TEXTS])
        by (destruct Hx as [<- | [<- | []]]; [ left | right; left ]; reflexivity).
      apply (proj2 (ObjFamily.Qfam_id2 (v_s st0) st x Hi HQ)) in E.
      apply N. rewrite E. destruct Hx as [<- | [<- | []]]; [ do 3 right; left | do 4 right; left ]; reflexivity. }
    pose proof StoreKeeps.in_mrh as (I1 & I2 & I3).
    pose proof (StoreKeeps.deact_pc lp bm Hbm_sym bc oc0 SafeB Hbc_sym pool k Hp m m1 S (pc_of_P _ HP)
                  (R OW.MARIOS ltac:(right; right; left; reflexivity) I1)
                  (R OW.REDS ltac:(right; right; right; left; reflexivity) I2)
                  (R OW.HSTARS ltac:(left; reflexivity) I3)
                  (Rpc OW.POLES (or_introl eq_refl)) (Rpc OW.CANS (or_intror (or_introl eq_refl)))) as Hpc1.
    assert (HP1 : Pobjl m1) by exact (P_of_pc _ Hpc1).
    split; [ exact HP1 | split ].
    - apply (vo_unch lp pool (k * OW.OSZ) m m1 st0 (PK.vm_depth st0 H0)); [ | exact HV ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros z Hz' (_ & Hz2).
      unfold OW.O_CMD, OW.O_FLAGS in *. cbn [size_chunk] in Hz'. lia.
    - apply (Hxs pool hd k m m1 Hp HP HP1); [ | | | | exact HX ].
      + intros la Sl. apply rings_link.
        * intros j _. rewrite !ld32_load.
          split; apply (Mem.load_store_other _ _ _ _ _ _ S); right;
            unfold OW.O_PREV, OW.O_NEXT, OW.O_FLAGS, OW.OSZ; cbn [size_chunk]; lia.
        * intros z. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). left.
          apply (SNE _ _ _ _ Sl Hp); idne.
      + intros j. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). right.
        unfold OW.OSZ, OW.O_CMD, OW.O_FLAGS. cbn [size_chunk]. lia.
      + apply tsa_ld. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. apply (SNE _ _ _ _ Sb Hp); idne.
      + exact (StepFree.sfr_store lp bm m m1 _ _ pool _ _ (proj1 (proj2 HP)) Hp eq_refl S).
  Qed.

  (* ---- the field form (ObjFld, 2026-11-08): a non-pointer store into
     slot k's bytes [d, n), off every frame read (the census windows of
     FieldWinCensus), keeps the ghost ---- *)
  Lemma fld_gtP : forall (Pv : block -> Prop), (forall b, Pv b -> SafeB b) ->
    (forall b, Pv b -> exists id, Genv.find_symbol G id = Some b) ->
    forall XF, xf_st XF -> forall pool hd k js st0 m m1 ch z0 v d n,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> 0 <= js < OW.NSLOT ->
    (List.length (v_k st0) <= 8)%nat ->
    (136 <= d /\ d <= n <= 460
     /\ forall off e, (e <= 156 \/ 160 <= off) -> (e <= 400 \/ 404 <= off) -> FieldWin.ucl off e ->
          e <= d \/ n <= off) ->
    (n <= 324 \/ 328 <= d) ->
    js * OW.OSZ + d <= z0 /\ z0 + size_chunk ch <= js * OW.OSZ + n ->
    BhvStep.cvok Pv ch v ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store ch m pool z0 v = Some m1 ->
    (forall k', OW.can_traj G pool m k' -> OW.can_traj G pool m1 k') ->
    (forall k', OW.lid_at G pool m k' -> OW.lid_at G pool m1 k') ->
    (forall k', OW.flg_at G pool m k' -> OW.flg_at G pool m1 k') ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros Pv PS PG XF Hxs pool hd k js st0 m m1 ch z0 v d n Hp Hk Hj Hd Hdn H47 Hz Hv (HP & HV & HX) S KT KL KF.
    pose proof (pc_of_P _ HP) as Hpc.
    assert (HP1 : Pobjl m1) by (apply P_of_pc; eapply ObjFld.fld_pc_t; eassumption).
    split; [ exact HP1 | split ].
    - apply (vo_unch lp pool (k * OW.OSZ) m m1 st0 Hd); [ | exact HV ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros z Hz' (_ & Hz2).
      destruct Hdn as (D1 & D2 & _). cbn [size_chunk] in Hz'. pose proof (size_chunk_pos ch).
      unfold OW.O_CMD, OW.OSZ, OW.NSLOT in *. lia.
    - apply (Hxs pool hd k m m1 Hp HP HP1); [ | | | | exact HX ].
      + intros la Sl. eapply ObjFld.fld_rings; try eassumption. apply (SNE _ _ _ _ Sl Hp); idne.
      + intros j. rewrite !ld32_load. eapply ObjFld.fld_vm; try eassumption; unfold OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia.
      + apply tsa_ld. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. apply (SNE _ _ _ _ Sb Hp); idne.
      + exact (StepFree.sfr_store lp bm m m1 _ _ pool _ _ (proj1 (proj2 HP)) Hp eq_refl S).
  Qed.

  Lemma fld_gt : forall XF, xf_st XF -> forall pool hd k js st0 m m1 ch z0 v d n,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> 0 <= js < OW.NSLOT ->
    (List.length (v_k st0) <= 8)%nat ->
    (136 <= d /\ d <= n <= 460
     /\ forall off e, (e <= 156 \/ 160 <= off) -> (e <= 400 \/ 404 <= off) -> FieldWin.ucl off e ->
          e <= d \/ n <= off) ->
    (n <= 324 \/ 328 <= d) ->
    js * OW.OSZ + d <= z0 /\ z0 + size_chunk ch <= js * OW.OSZ + n ->
    BhvStep.cvok (fun _ => False) ch v ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store ch m pool z0 v = Some m1 ->
    (forall k', OW.can_traj G pool m k' -> OW.can_traj G pool m1 k') ->
    (forall k', OW.lid_at G pool m k' -> OW.lid_at G pool m1 k') ->
    (forall k', OW.flg_at G pool m k' -> OW.flg_at G pool m1 k') ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof. exact (fld_gtP (fun _ => False) (fun b F => False_ind _ F) (fun b F => False_ind _ F)). Qed.

  (* a window off obj_w's reads too (ucl_h; 2026-11-09: the cannon's home
     is no window): the trajectory pin stays (ObjFld.kt_win) *)
  Lemma fld_gP : forall (Pv : block -> Prop) (PS : forall b, Pv b -> SafeB b)
    (PG : forall b, Pv b -> exists id, Genv.find_symbol G id = Some b),
    forall XF, xf_st XF -> forall pool hd k js st0 m m1 ch z0 v d n,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> 0 <= js < OW.NSLOT ->
    (List.length (v_k st0) <= 8)%nat ->
    (136 <= d /\ d <= n <= 460
     /\ forall off e, (e <= 156 \/ 160 <= off) -> (e <= 400 \/ 404 <= off) -> FieldWin.ucl_h off e ->
          e <= d \/ n <= off) ->
    js * OW.OSZ + d <= z0 /\ z0 + size_chunk ch <= js * OW.OSZ + n ->
    BhvStep.cvok Pv ch v ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store ch m pool z0 v = Some m1 ->
    (forall k', OW.flg_at G pool m k' -> OW.flg_at G pool m1 k') ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros Pv PS PG XF Hxs pool hd k js st0 m m1 ch z0 v d n Hp Hk Hj Hd (D1 & D2 & Dh) Hz Hv HG S KF.
    assert (Hdn : 136 <= d /\ d <= n <= 460
     /\ forall off e, (e <= 156 \/ 160 <= off) -> (e <= 400 \/ 404 <= off) -> FieldWin.ucl off e ->
          e <= d \/ n <= off) by exact (conj D1 (conj D2 (ObjFld.dn_weak d n Dh))).
    assert (H47 : n <= 324 \/ 328 <= d).
    { destruct (Dh 324 328 ltac:(lia) ltac:(lia) ltac:(unfold FieldWin.ucl_h; lia)) as [L | L]; [ right | left ]; exact L. }
    pose proof (pc_of_P _ (proj1 HG)) as Hpc.
    apply (fld_gtP Pv PS PG XF Hxs pool hd k js st0 m m1 ch z0 v d n Hp Hk Hj Hd Hdn H47 Hz Hv HG S);
      [ eapply ObjFld.kt_win; eassumption | eapply ObjFld.kl_win; eassumption | exact KF ].
  Qed.

  Lemma fld_g : forall XF, xf_st XF -> forall pool hd k js st0 m m1 ch z0 v d n,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> 0 <= js < OW.NSLOT ->
    (List.length (v_k st0) <= 8)%nat ->
    (136 <= d /\ d <= n <= 460
     /\ forall off e, (e <= 156 \/ 160 <= off) -> (e <= 400 \/ 404 <= off) -> FieldWin.ucl_h off e ->
          e <= d \/ n <= off) ->
    js * OW.OSZ + d <= z0 /\ z0 + size_chunk ch <= js * OW.OSZ + n ->
    BhvStep.cvok (fun _ => False) ch v ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store ch m pool z0 v = Some m1 ->
    (forall k', OW.flg_at G pool m k' -> OW.flg_at G pool m1 k') ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof. exact (fld_gP (fun _ => False) (fun b F => False_ind _ F) (fun b F => False_ind _ F)). Qed.

  (* a census window field's 4 bytes *)
  Lemma fld_win_g : forall XF, xf_st XF -> forall pool hd k st0 m m1 ch f v,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    In f FieldWinCensus.win_fields_ow -> size_chunk ch <= 4 -> BhvStep.cvok (fun _ => False) ch v ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store ch m pool (k * OW.OSZ + 136 + 4 * f) v = Some m1 ->
    (* FLG (2026-12-25): a store of oFlags itself *)
    (f = 1 -> OW.flg_at G pool m k -> OW.flg_at G pool m1 k) ->
    ~ In (v_s st0) OW.vel_ids ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros XF Hxs pool hd k st0 m m1 ch f v Hp Hk H0 Hf Hs Hv HG S H1f Nv.
    destruct (ObjFld.field_dn f Hf) as (F1 & F2 & _).
    apply (fld_g XF Hxs pool hd k k st0 m m1 ch (k * OW.OSZ + 136 + 4 * f) v (136 + 4 * f) (140 + 4 * f) Hp Hk Hk (PK.vm_depth st0 H0)
             (ObjFld.field_dn f Hf)); [ lia | exact Hv | exact HG | exact S | ].
    refine (OF.flg_st G pool m m1 ch k f v S Hs ltac:(lia) H1f _). intros _ s Iv.
    destruct (OW.runs G pool m k s) eqn:R; [ exfalso | reflexivity ].
    apply Nv. rewrite (proj1 (runs_Vo lp pool k m st0 s (proj1 (proj2 HG))) R). exact Iv.
  Qed.

  (* the census (FieldWinCensus): every reachable SET_FLOAT / ADD_INT /
     OR_INT / SET_INT_RAND_RSHIFT / ANIMATE_TEXTURE word writes a window
     field.  PERF TRAP: stated inline (see BhvStep.chk42_ok) *)
  Lemma win_ops_ok :
    forallb (fun st => if existsb (Z.eqb (opc st)) [14; 15; 17; 19; 51; 52]
                       then existsb (Z.eqb (byte2 (w0 st)))
                              [1; 3; 10; 12; 16; 18; 19; 20; 21; 22; 23; 26; 28; 29; 38; 40; 41; 52;
                               58; 59; 61; 67]
                       else true) vm_tab = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma win_op : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w ->
    In (Z.shiftr w 24) [14; 15; 17; 19; 51; 52] -> In (byte2 w) FieldWinCensus.win_fields_ow.
  Proof.
    intros st w Hst Hw Ho. pose proof win_ops_ok as A. rewrite forallb_forall in A. specialize (A st Hst).
    unfold opc, w0 in A. rewrite Hw in A.
    assert (E : existsb (Z.eqb (Z.shiftr w 24)) [14; 15; 17; 19; 51; 52] = true)
      by (apply existsb_exists; exists (Z.shiftr w 24); split; [ exact Ho | apply Z.eqb_refl ]).
    rewrite E in A. apply existsb_exists in A as (f & Hf & Ef). apply Z.eqb_eq in Ef.
    rewrite FieldWinCensus.win_fields_ow_value, Ef. exact Hf.
  Qed.

  (* SET_INT's reachable fields: 5, 42, or a window -- or (2026-11-14) the
     box byte 47, which obj_w's slot table reads: its one writer
     (bhvSpawnedStar word 2) is in no live script *)
  Lemma set47_dead :
    (fun lv => forallb (fun st => if (opc st =? 16) && (byte2 (w0 st) =? 47)
                                  then negb (existsb (Pos.eqb (v_s st)) lv) else true) vm_tab) OW.live_bhvs = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma set47_live : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 16 ->
    byte2 w = 47 -> In (v_s st) OW.live_bhvs -> False.
  Proof.
    intros st w Hst Hw Ho E47 Hl. pose proof set47_dead as A. cbv beta in A. rewrite forallb_forall in A.
    specialize (A st Hst). cbv beta in A.
    (* rewrite the guard and the lookup by closed equations: no reduction on A
       (a cbn there made the kernel compare the guard with existsb over
       live_bhvs and evaluate the closure at Qed) *)
    assert (C : andb (Z.eqb (opc st) 16) (Z.eqb (byte2 (w0 st)) 47) = true).
    { assert (W : w0 st = w) by (unfold w0; rewrite Hw; reflexivity).
      unfold opc. rewrite W, Ho, E47. reflexivity. }
    assert (E : existsb (Pos.eqb (v_s st)) OW.live_bhvs = true)
      by (apply existsb_exists; exists (v_s st); split; [ exact Hl | apply Pos.eqb_refl ]).
    rewrite C, E in A. discriminate A.
  Qed.

  Lemma set_ops_ok :
    forallb (fun st => if opc st =? 16
                       then existsb (Z.eqb (byte2 (w0 st)))
                              [5; 42; 47; 1; 3; 10; 12; 16; 18; 19; 20; 21; 22; 23; 26; 28; 29; 38; 40; 41; 52;
                               58; 59; 61; 67]
                       else true) vm_tab = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma set_op : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 16 ->
    byte2 w = 5 \/ byte2 w = 42 \/ byte2 w = 47 \/ In (byte2 w) FieldWinCensus.win_fields_ow.
  Proof.
    intros st w Hst Hw Ho. pose proof set_ops_ok as A. rewrite forallb_forall in A. specialize (A st Hst).
    unfold opc, w0 in A. rewrite Hw, Ho in A. cbn [Z.eqb] in A.
    apply existsb_exists in A as (f & Hf & Ef). apply Z.eqb_eq in Ef.
    rewrite FieldWinCensus.win_fields_ow_value, Ef.
    cbn [In] in Hf. destruct Hf as [<- | [<- | [<- | Hf]]];
      [ left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; exact Hf ].
  Qed.

  (* FLG: the running script's own store of field 1 (ObjFlags.f1_keep) *)
  Ltac f1_side HG Hst HQ Hw Ho S :=
    let E1 := fresh "E1" in intros E1;
    refine (OF.f1_keep lp _ _ _ _ _ _ _ _ _ (proj1 (proj2 HG)) Hst HQ Hw _ E1 S _ _);
    [ rewrite Ho; unfold OF.F1OPS; cbn [In]; repeat (first [ left; reflexivity | right ]) | cbn [size_chunk]; lia
    | rewrite Ho; first [ let X := fresh in intros X; discriminate X |
        (* no bare discriminate / eassumption: they evaluate the Mem.store hypothesis and hang *)
        intros _; match goal with L : Mem.load Mint32 _ _ _ = Some (Vint ?o) |- _ =>
                    exact (conj eq_refl (ex_intro _ o (conj L eq_refl))) end ] ].

  Ltac wf_side := first [ rewrite FieldWinCensus.win_fields_ow_value; cbn [In]; repeat (first [ left; reflexivity | right ])
                        | cbn [size_chunk]; lia | exact I | cbn; exact I ].

  (* ---- the window-field ghost keeps PROVED (ObjFld + the census) ---- *)
  Lemma setf_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.setf_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 m st w m1 HG Hst HQ Hw Ho S.
    refine (fld_win_g XF Hxs pool hd k st0 m m1 _ (byte2 w) _ Hp Hk H0 _ _ _ HG S _ (OF.nvel _ _ HQ)); [ | wf_side | wf_side | f1_side HG Hst HQ Hw Ho S ].
    apply (win_op st w Hst Hw). rewrite Ho. cbn [In]. repeat (first [ left; reflexivity | right ]).
  Qed.

  Lemma addi_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.addi_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 m st w old m1 HG Hst HQ Hw Ho Lo S.
    refine (fld_win_g XF Hxs pool hd k st0 m m1 _ (byte2 w) _ Hp Hk H0 _ _ _ HG S _ (OF.nvel _ _ HQ)); [ | wf_side | wf_side | f1_side HG Hst HQ Hw Ho S ].
    apply (win_op st w Hst Hw). rewrite Ho. cbn [In]. repeat (first [ left; reflexivity | right ]).
  Qed.

  (* ---- the RNG rows (M18): the call is u16 INT stores into gRandomSeed16
     (BhvStep.seed_ch, from random_u16's body), each keeping Pc
     (ClearKeep.gstore_keep: an int into a global no clause reads), the
     slot's VM cells, the rings, the commands and the time-stop cell; then
     ONE store into the slot ---- *)
  Lemma seed_ld : forall sb g g1, BhvStep.seed_ch sb g g1 ->
    forall ch b z, b <> sb -> Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros sb g g1 H ch b z N. induction H as [| g1 i g2 _ IH S]; [ reflexivity | ].
    rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact IH | left; exact N ].
  Qed.

  Lemma seed_pc : forall sb g g1, Genv.find_symbol G BS._gRandomSeed16 = Some sb ->
    BhvStep.seed_ch sb g g1 -> Pc g -> Pc g1.
  Proof.
    intros sb g g1 Hsb H Hp. induction H as [| g1 i g2 _ IH S]; [ exact Hp | ].
    exact (ClearKeep.gstore_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 BS._gRandomSeed16 sb Mint16unsigned 0 i g1 g2
             Hsb ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) S IH).
  Qed.

  Lemma seed_gp : forall XF, xf_st XF -> forall pool hd k st0 sb g g1,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G BS._gRandomSeed16 = Some sb ->
    In st0 vm_tab ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) g -> BhvStep.seed_ch sb g g1 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) g1.
  Proof.
    intros XF Hxs pool hd k st0 sb g g1 Hp Hsb H0 (HP & HV & HX) C.
    assert (Hps : pool <> sb) by (apply (SNE _ _ _ _ Hp Hsb); idne).
    assert (HP1 : Pobjl g1) by exact (P_of_pc _ (seed_pc sb g g1 Hsb C (pc_of_P _ HP))).
    split; [ exact HP1 | split ].
    - apply (vo_unch lp pool (k * OW.OSZ) g g1 st0 (PK.vm_depth st0 H0)); [ | exact HV ].
      eapply Mem.unchanged_on_implies; [ exact (BhvStep.seed_ch_psd sb _ _ C) | ].
      intros b o (-> & _) _. exact Hps.
    - apply (Hxs pool hd k g g1 Hp HP HP1); [ | | | | exact HX ].
      + intros la Sl. apply rings_link.
        * intros j _. rewrite !ld32_load. split; apply (seed_ld sb g g1 C); exact Hps.
        * intros z. rewrite !ld32_load. apply (seed_ld sb g g1 C). apply (SNE _ _ _ _ Sl Hsb); idne.
      + intros j. rewrite !ld32_load. apply (seed_ld sb g g1 C). exact Hps.
      + apply tsa_ld. intros b Sb. apply (seed_ld sb g g1 C). apply (SNE _ _ _ _ Sb Hsb); idne.
      + exact (StepFree.sfr_ld lp bm g g1 (proj1 (proj2 HP)) (fun b z _ Kb => seed_ld sb g g1 C Mint32 b z (StepFree.kb_ne G _ sb Hsb eq_refl b Kb))).
  Qed.

  (* SET_INT_RAND_RSHIFT (opcode 19): its field is a window (win_op) *)
  Lemma sir_g : forall XF, xf_st XF -> forall pool hd k st0 sb,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G BS._gRandomSeed16 = Some sb ->
    0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.sir_keep pool (k * OW.OSZ) sb (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 sb Hp Hsb Hk H0 m st w z u ri m1 m2 HG Hst HQ Hw Ho _ _ _ C S.
    pose proof (seed_gp XF Hxs pool hd k st0 sb m m1 Hp Hsb H0 HG C) as HG1.
    refine (fld_win_g XF Hxs pool hd k st0 m1 m2 _ (byte2 w) _ Hp Hk H0 _ _ _ HG1 S _ (OF.nvel _ _ HQ)); [ | wf_side | wf_side | f1_side HG1 Hst HQ Hw Ho S ].
    apply (win_op st w Hst Hw). rewrite Ho. cbn [In]. repeat (first [ left; reflexivity | right ]).
  Qed.

  (* ---- field 27 (M19, HsKeep): a non-pointer store at slot k's
     rawData[27] (oHiddenStarTriggerCounter) keeps the ghost.  The clauses
     reading it name a slot running bhvHiddenRedCoinStar (obj_w) or are
     PhiW's reads of Mario's slot (bhvMario) and of his collided / used
     objects (slot k re-pinned: its pole / cannon cells are off 244); slot
     k runs neither script: no state of those two is at a SET_RANDOM_FLOAT
     / SET_RANDOM_INT word (HsKeep.rnd_ne, computed), and st's family
     keeps them (Qfam_tab) ---- *)
  Lemma hs_g : forall XF, xf_st XF -> forall pool hd k st0 st w m m1 ch v,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    In st vm_tab -> ObjFamily.Qfam (v_s st0) st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 20 \/ Z.shiftr w 24 = 21 ->
    size_chunk ch = 4 -> BhvStep.cvok (fun _ => False) ch v ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store ch m pool (k * OW.OSZ + OW.O_HSCOUNT) v = Some m1 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros XF Hxs pool hd k st0 st w m m1 ch v Hp Hk H0 Hst HQ Hw Ho Hch Hv (HP & HV & HX) S.
    pose proof (HsKeep.rnd_ne st w Hst Hw Ho) as N.
    assert (R : forall x, In x OW.tab_scripts -> In x [OW.MARIOS; OW.HSTARS] ->
                  OW.runs G pool m k x = false).
    { intros x Ht Hx. destruct (OW.runs G pool m k x) eqn:E; [ exfalso | reflexivity ].
      apply (proj1 (runs_Vo lp pool k m st0 x HV)) in E.
      apply (proj2 (ObjFamily.Qfam_tab (v_s st0) st x Ht HQ)) in E.
      apply N. rewrite E. exact Hx. }
    pose proof (HsKeep.hs_pc lp bm Hbm_sym bc oc0 SafeB Hbc_sym pool k Hp Hk m m1 ch v Hch Hv S (pc_of_P _ HP)
                  (R OW.MARIOS ltac:(right; right; left; reflexivity) ltac:(left; reflexivity))
                  (R OW.HSTARS ltac:(left; reflexivity) ltac:(right; left; reflexivity))) as Hpc1.
    assert (HP1 : Pobjl m1) by exact (P_of_pc _ Hpc1).
    assert (E244 : OW.O_HSCOUNT = 244) by reflexivity.
    rewrite E244 in S.
    split; [ exact HP1 | split ].
    - apply (vo_unch lp pool (k * OW.OSZ) m m1 st0 (PK.vm_depth st0 H0)); [ | exact HV ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros z Hz' (_ & Hz2).
      rewrite Hch in Hz'. unfold OW.O_CMD in *. lia.
    - apply (Hxs pool hd k m m1 Hp HP HP1); [ | | | | exact HX ].
      + intros la Sl. apply rings_link.
        * intros j _. rewrite !ld32_load.
          split; apply (Mem.load_store_other _ _ _ _ _ _ S); right; rewrite Hch;
            unfold OW.O_PREV, OW.O_NEXT, OW.OSZ; cbn [size_chunk]; lia.
        * intros z. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). left.
          apply (SNE _ _ _ _ Sl Hp); idne.
      + intros j. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Hch.
        unfold OW.OSZ, OW.O_CMD. cbn [size_chunk]. lia.
      + apply tsa_ld. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. apply (SNE _ _ _ _ Sb Hp); idne.
      + exact (StepFree.sfr_store lp bm m m1 _ _ pool _ _ (proj1 (proj2 HP)) Hp eq_refl S).
  Qed.

  Lemma f27 : forall k, k * OW.OSZ + 136 + 4 * 27 = k * OW.OSZ + OW.O_HSCOUNT.
  Proof. intros k. unfold OW.O_HSCOUNT. cbn. lia. Qed.

  Lemma srf27_g : forall XF, xf_st XF -> forall pool hd k st0 sb,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G BS._gRandomSeed16 = Some sb ->
    0 <= k < OW.NSLOT -> In st0 vm_tab ->
    ObjRows.srf27_keep lp bm bc oc0 SafeB pool (k * OW.OSZ) sb st0 (XF hd pool k).
  Proof.
    intros XF Hxs pool hd k st0 sb Hp Hsb Hk H0 m st w z u m1 m2 HG Hst HQ Hw Ho E27 _ _ C S.
    pose proof (seed_gp XF Hxs pool hd k st0 sb m m1 Hp Hsb H0 HG C) as HG1.
    rewrite E27, f27 in S.
    exact (hs_g XF Hxs pool hd k st0 st w m1 m2 Mfloat32 _ Hp Hk H0 Hst HQ Hw (or_introl Ho) eq_refl I HG1 S).
  Qed.

  (* SET_RANDOM_INT (opcode 21): its one reachable field is 27 (HsKeep.sri_fld) *)
  Lemma sri_g : forall XF, xf_st XF -> forall pool hd k st0 sb,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G BS._gRandomSeed16 = Some sb ->
    0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.sri_keep pool (k * OW.OSZ) sb (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 sb Hp Hsb Hk H0 m st w z u ri m1 m2 HG Hst HQ Hw Ho _ _ _ C S.
    pose proof (seed_gp XF Hxs pool hd k st0 sb m m1 Hp Hsb H0 HG C) as HG1.
    rewrite (HsKeep.sri_fld st w Hst Hw Ho), f27 in S.
    exact (hs_g XF Hxs pool hd k st0 st w m1 m2 Mint32 (Vint (Int.add ri (BhvStep.s16_of w))) Hp Hk H0 Hst HQ Hw (or_intror Ho) eq_refl I HG1 S).
  Qed.

  (* ---- the hitbox cells (M20, HbKeep): a non-pointer store into slot
     k's [504, 512) keeps the ghost when slot k runs neither bhvMario nor
     bhvPoleGrabbing and runs bhvCannon or no special script; the facts
     come from st0 (runs_Vo) and the ring (xf_ring) ---- *)
  Lemma hb_gp : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0 m m1 ch v z0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    v_s st0 <> OW.MARIOS -> v_s st0 <> OW.POLES -> v_s st0 <> OW.REDS -> (v_s st0 = OW.CANS \/ ~ In (v_s st0) OW.sp_scripts) ->
    size_chunk ch = 4 -> BhvStep.cvok (fun _ => False) ch v ->
    k * OW.OSZ + 504 <= z0 /\ z0 + 4 <= k * OW.OSZ + 524 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store ch m pool z0 v = Some m1 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros XF Hxs Hxr pool hd k st0 m m1 ch v z0 Hp Hk H0 Nm Np Nr Hc Hch Hv Hz (HP & HV & HX) S.
    assert (Rf : forall x, x <> v_s st0 -> OW.runs G pool m k x = false).
    { intros x N. destruct (OW.runs G pool m k x) eqn:E; [ | reflexivity ].
      exfalso. apply N. symmetry. exact (proj1 (runs_Vo lp pool k m st0 x HV) E). }
    assert (Hcase : OW.runs G pool m k OW.CANS = true
                    \/ (forall s, In s OW.sp_scripts -> OW.runs G pool m k s = false)).
    { destruct Hc as [E | N]; [ left; exact (proj2 (runs_Vo lp pool k m st0 OW.CANS HV) E) | right ].
      intros s Hs. apply Rf. intros E. apply N. rewrite <- E. exact Hs. }
    assert (Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
              OW.rings m pool la = Some rs -> In k (concat rs))
      by (intros la rs Sl Hr; exact (Hxr pool hd k m Hp Hk HX la rs Sl Hr)).
    pose proof (HbKeep.hb_pc lp bm Hbm_sym bc oc0 SafeB Hbc_sym pool k Hp Hk m m1 ch v Hch Hv z0 Hz S
                  (pc_of_P _ HP) (Rf OW.MARIOS (fun E => Nm (eq_sym E))) (Rf OW.POLES (fun E => Np (eq_sym E)))
                  (Rf OW.REDS (fun E => Nr (eq_sym E))) Hring Hcase) as Hpc1.
    assert (HP1 : Pobjl m1) by exact (P_of_pc _ Hpc1).
    split; [ exact HP1 | split ].
    - apply (vo_unch lp pool (k * OW.OSZ) m m1 st0 (PK.vm_depth st0 H0)); [ | exact HV ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros z Hz' (_ & Hz2).
      rewrite Hch in Hz'. unfold OW.O_CMD in *. lia.
    - apply (Hxs pool hd k m m1 Hp HP HP1); [ | | | | exact HX ].
      + intros la Sl. apply rings_link.
        * intros j _. rewrite !ld32_load.
          split; apply (Mem.load_store_other _ _ _ _ _ _ S); right; rewrite Hch;
            unfold OW.O_PREV, OW.O_NEXT, OW.OSZ in *; cbn [size_chunk]; lia.
        * intros z. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). left.
          apply (SNE _ _ _ _ Sl Hp); idne.
      + intros j. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Hch.
        unfold OW.OSZ, OW.O_CMD in *. cbn [size_chunk]. lia.
      + apply tsa_ld. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. apply (SNE _ _ _ _ Sb Hp); idne.
      + exact (StepFree.sfr_store lp bm m m1 _ _ pool _ _ (proj1 (proj2 HP)) Hp eq_refl S).
  Qed.

  (* SET_HITBOX (opcode 35) outside the pole window: bhvMario's word is the
     open ObjRows.hbm_keep (its stores pinned to 37.0f / 160.0f,
     HbKeep.mario_hb_val); every other word's slot runs bhvCannon or no
     special script (HbKeep.hb_cls), and st's family carries that to st0 *)
  Lemma hb_g : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    ObjRows.hbm_keep lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) ->
    BhvStep.hb_keep pool (k * OW.OSZ) (ObjRows.GPn lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs Hxr pool hd k st0 Hp Hk H0 Km m st w z m1 m2 (Hnw & HG) Hst HQ Hw Ho Hz S1 S2.
    split; [ exact Hnw | ].
    destruct (HbKeep.hb_cls st w Hst Hw Ho Hnw) as (Np & Nr & Hc).
    assert (Nr0 : v_s st0 <> OW.REDS)
      by (intros E; exact (Nr (proj2 (ObjFamily.Qfam_tab (v_s st0) st OW.REDS ltac:(right; right; right; left; reflexivity) HQ) E))).
    assert (EM : v_s st = OW.MARIOS <-> v_s st0 = OW.MARIOS)
      by (apply (ObjFamily.Qfam_tab (v_s st0) st OW.MARIOS); [ right; right; left; reflexivity | exact HQ ]).
    destruct (Pos.eq_dec (v_s st) OW.MARIOS) as [Em | Nm].
    - destruct (HbKeep.mario_hb_val st w z Hst Em Hw Ho Hz) as (E1 & E2).
      rewrite E1 in S1. rewrite E2 in S2.
      exact (Km m m1 m2 (proj1 EM Em) HG S1 S2).
    - assert (Nm0 : v_s st0 <> OW.MARIOS) by (intros E; exact (Nm (proj2 EM E))).
      assert (Np0 : v_s st0 <> OW.POLES)
        by (intros E; exact (Np (proj2 (ObjFamily.Qfam_id2 (v_s st0) st OW.POLES ltac:(left; reflexivity) HQ) E))).
      assert (Hc0 : v_s st0 = OW.CANS \/ ~ In (v_s st0) OW.sp_scripts).
      { destruct Hc as [E | [E | N]]; [ exfalso; exact (Nm E) | left | right ].
        - exact (proj1 (ObjFamily.Qfam_id2 (v_s st0) st OW.CANS ltac:(right; left; reflexivity) HQ) E).
        - intros Hin. apply N. exact (proj2 (ObjFamily.Qfam_sp (v_s st0) st HQ) Hin). }
      assert (HG1 := hb_gp XF Hxs Hxr pool hd k st0 m m1 Mfloat32 _ (k * OW.OSZ + 504) Hp Hk H0 Nm0 Np0 Nr0 Hc0
                       eq_refl I ltac:(lia) HG S1).
      exact (hb_gp XF Hxs Hxr pool hd k st0 m1 m2 Mfloat32 _ (k * OW.OSZ + 508) Hp Hk H0 Nm0 Np0 Nr0 Hc0
               eq_refl I ltac:(lia) HG1 S2).
  Qed.

  (* M22: SET_HITBOX_WITH_OFFSET (opcode 43, BhvStep.hbo_keep): its
     reachable words are the 1-Up scripts' (HbKeep.hbo_cls: no bhvMario,
     no bhvPoleGrabbing, no special script; st's family carries that to
     st0), and its three stores (radius @504, height @508, down offset
     @520) are hb_gp's, the hole widened to [504, 524) *)
  Lemma hbo_g : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.hbo_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs Hxr pool hd k st0 Hp Hk H0 m st w z z2 m1 m2 m3 HG Hst HQ Hw Ho Hz Hz2 S1 S2 S3.
    destruct (HbKeep.hbo_cls st w Hst Hw Ho) as (Np & Nm & Nr & Ns).
    assert (Nr0 : v_s st0 <> OW.REDS)
      by (intros E; exact (Nr (proj2 (ObjFamily.Qfam_tab (v_s st0) st OW.REDS ltac:(right; right; right; left; reflexivity) HQ) E))).
    assert (EM : v_s st = OW.MARIOS <-> v_s st0 = OW.MARIOS)
      by (apply (ObjFamily.Qfam_tab (v_s st0) st OW.MARIOS); [ right; right; left; reflexivity | exact HQ ]).
    assert (Nm0 : v_s st0 <> OW.MARIOS) by (intros E; exact (Nm (proj2 EM E))).
    assert (Np0 : v_s st0 <> OW.POLES)
      by (intros E; exact (Np (proj2 (ObjFamily.Qfam_id2 (v_s st0) st OW.POLES ltac:(left; reflexivity) HQ) E))).
    assert (Hc0 : v_s st0 = OW.CANS \/ ~ In (v_s st0) OW.sp_scripts).
    { right. intros Hin. apply Ns. exact (proj2 (ObjFamily.Qfam_sp (v_s st0) st HQ) Hin). }
    assert (HG1 := hb_gp XF Hxs Hxr pool hd k st0 m m1 Mfloat32 _ (k * OW.OSZ + 504) Hp Hk H0 Nm0 Np0 Nr0 Hc0
                     eq_refl I ltac:(lia) HG S1).
    assert (HG2 := hb_gp XF Hxs Hxr pool hd k st0 m1 m2 Mfloat32 _ (k * OW.OSZ + 508) Hp Hk H0 Nm0 Np0 Nr0 Hc0
                     eq_refl I ltac:(lia) HG1 S2).
    exact (hb_gp XF Hxs Hxr pool hd k st0 m2 m3 Mfloat32 _ (k * OW.OSZ + 520) Hp Hk H0 Nm0 Np0 Nr0 Hc0
             eq_refl I ltac:(lia) HG2 S3).
  Qed.

  (* M21: SET_HITBOX(37, 160) at a bhvMario slot (ObjRows.hbm_keep):
     HbKeep.hbm_pc, one store at a time -- the radius (504, unread) and
     the height 160.0f (508, = ObjWorld.MH_160, which row 4 and ffw_hh
     accept) *)
  Lemma hbm_gp : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0 m m1 ch v z0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    v_s st0 = OW.MARIOS -> size_chunk ch = 4 -> BhvStep.cvok (fun _ => False) ch v ->
    z0 = k * OW.OSZ + 504 \/ (z0 = k * OW.OSZ + 508 /\ ch = Mfloat32 /\ v = Vsingle OW.MH_160) ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store ch m pool z0 v = Some m1 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros XF Hxs Hxr pool hd k st0 m m1 ch v z0 Hp Hk H0 Em Hch Hv Hval (HP & HV & HX) S.
    assert (Hz : k * OW.OSZ + 504 <= z0 /\ z0 + 4 <= k * OW.OSZ + 524)
      by (destruct Hval as [-> | (-> & _)]; lia).
    assert (RmM : OW.runs G pool m k OW.MARIOS = true) by exact (proj2 (runs_Vo lp pool k m st0 OW.MARIOS HV) Em).
    assert (RpM : OW.runs G pool m k OW.POLES = false).
    { destruct (OW.runs G pool m k OW.POLES) eqn:E; [ exfalso | reflexivity ].
      pose proof (proj1 (runs_Vo lp pool k m st0 OW.POLES HV) E) as E2. rewrite Em in E2.
      vm_compute in E2. discriminate E2. }
    assert (Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
              OW.rings m pool la = Some rs -> In k (concat rs))
      by (intros la rs Sl Hr; exact (Hxr pool hd k m Hp Hk HX la rs Sl Hr)).
    pose proof (HbKeep.hbm_pc lp bm Hbm_sym bc oc0 SafeB Hbc_sym pool k Hp Hk m m1 ch v Hch Hv z0 Hz S
                  (pc_of_P _ HP) RmM RpM Hring Hval) as Hpc1.
    assert (HP1 : Pobjl m1) by exact (P_of_pc _ Hpc1).
    split; [ exact HP1 | split ].
    - apply (vo_unch lp pool (k * OW.OSZ) m m1 st0 (PK.vm_depth st0 H0)); [ | exact HV ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros z Hz' (_ & Hz2).
      rewrite Hch in Hz'. unfold OW.O_CMD in *. lia.
    - apply (Hxs pool hd k m m1 Hp HP HP1); [ | | | | exact HX ].
      + intros la Sl. apply rings_link.
        * intros j _. rewrite !ld32_load.
          split; apply (Mem.load_store_other _ _ _ _ _ _ S); right; rewrite Hch;
            unfold OW.O_PREV, OW.O_NEXT, OW.OSZ in *; cbn [size_chunk]; lia.
        * intros z. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). left.
          apply (SNE _ _ _ _ Sl Hp); idne.
      + intros j. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Hch.
        unfold OW.OSZ, OW.O_CMD in *. cbn [size_chunk]. lia.
      + apply tsa_ld. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. apply (SNE _ _ _ _ Sb Hp); idne.
      + exact (StepFree.sfr_store lp bm m m1 _ _ pool _ _ (proj1 (proj2 HP)) Hp eq_refl S).
  Qed.

  Lemma f160 : Vsingle (Float32.of_int (Int.repr 160)) = Vsingle OW.MH_160.
  Proof.
    assert (E : Float32.to_bits (Float32.of_int (Int.repr 160)) = Int.repr 1126170624)
      by (apply Int.same_if_eq; vm_compute; reflexivity).
    unfold OW.MH_160. rewrite <- E, Float32.of_to_bits. reflexivity.
  Qed.

  Lemma hbm_g : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    ObjRows.hbm_keep lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k).
  Proof.
    intros XF Hxs Hxr pool hd k st0 Hp Hk H0 m m1 m2 Em HG S1 S2.
    pose proof (hbm_gp XF Hxs Hxr pool hd k st0 m m1 Mfloat32 _ (k * OW.OSZ + 504) Hp Hk H0 Em eq_refl I
                  (or_introl eq_refl) HG S1) as HG1.
    exact (hbm_gp XF Hxs Hxr pool hd k st0 m1 m2 Mfloat32 _ (k * OW.OSZ + 508) Hp Hk H0 Em eq_refl I
             (or_intror (conj eq_refl (conj eq_refl f160))) HG1 S2).
  Qed.

  (* SET_RANDOM_FLOAT (opcode 20): its reachable fields are 10, 27, 28, 29;
     all but 27 are windows; 27 is srf27_g *)
  Lemma srf_ops_ok :
    forallb (fun st => if opc st =? 20 then existsb (Z.eqb (byte2 (w0 st))) [27; 10; 28; 29] else true) vm_tab = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma srf_op : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 20 ->
    byte2 w = 27 \/ In (byte2 w) FieldWinCensus.win_fields_ow.
  Proof.
    intros st w Hst Hw Ho. pose proof srf_ops_ok as A. rewrite forallb_forall in A. specialize (A st Hst).
    unfold opc, w0 in A. rewrite Hw, Ho in A. cbn [Z.eqb] in A.
    apply existsb_exists in A as (f & Hf & Ef). apply Z.eqb_eq in Ef.
    rewrite FieldWinCensus.win_fields_ow_value, Ef.
    cbn [In] in Hf. destruct Hf as [<- | Hf]; [ left; reflexivity | right ].
    cbn [In]. destruct Hf as [<- | [<- | [<- | []]]]; repeat (first [ left; reflexivity | right ]).
  Qed.

  Lemma srf_g : forall XF, xf_st XF -> forall pool hd k st0 sb,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G BS._gRandomSeed16 = Some sb ->
    0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.srf_keep pool (k * OW.OSZ) sb (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 sb Hp Hsb Hk H0 m st w z u m1 m2 HG Hst HQ Hw Ho Hz Hu C S.
    destruct (srf_op st w Hst Hw Ho) as [E | Hf];
      [ exact (srf27_g XF Hxs pool hd k st0 sb Hp Hsb Hk H0 m st w z u m1 m2 HG Hst HQ Hw Ho E Hz Hu C S) | ].
    pose proof (seed_gp XF Hxs pool hd k st0 sb m m1 Hp Hsb H0 HG C) as HG1.
    refine (fld_win_g XF Hxs pool hd k st0 m1 m2 Mfloat32 (byte2 w) _ Hp Hk H0 Hf ltac:(cbn [size_chunk]; lia) I HG1 S _ (OF.nvel _ _ HQ)).
    f1_side HG1 Hst HQ Hw Ho S.
  Qed.

  Lemma ori_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.ori_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 m st w old m1 HG Hst HQ Hw Ho Lo S.
    refine (fld_win_g XF Hxs pool hd k st0 m m1 _ (byte2 w) _ Hp Hk H0 _ _ _ HG S _ (OF.nvel _ _ HQ)); [ | wf_side | wf_side | f1_side HG Hst HQ Hw Ho S ].
    apply (win_op st w Hst Hw). rewrite Ho. cbn [In]. repeat (first [ left; reflexivity | right ]).
  Qed.

  Lemma atex_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.atex_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 m st w old m1 HG Hst HQ Hw Ho Lo S.
    refine (fld_win_g XF Hxs pool hd k st0 m m1 _ (byte2 w) _ Hp Hk H0 _ _ _ HG S _ (OF.nvel _ _ HQ)); [ | wf_side | wf_side | f1_side HG Hst HQ Hw Ho S ].
    apply (win_op st w Hst Hw). rewrite Ho. cbn [In]. repeat (first [ left; reflexivity | right ]).
  Qed.

  (* SET_INT: field 5 (bytes 156..160, which both frames exclude) and the
     windows PROVED; field 42 is set42_keep (PROVED M24, set42_g) *)
  Lemma set_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    ObjRows.set42_keep lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) ->
    BhvStep.set_keep pool (k * OW.OSZ) (ObjRows.GPn lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 K42 m st w m1 (Hnw & HG) Hst HQ Hw Ho S.
    split; [ exact Hnw | ].
    destruct (set_op st w Hst Hw Ho) as [E5 | [E42 | [E47 | Hf]]].
    3: { exfalso. exact (set47_live st w Hst Hw Ho E47 (ObjFamily.Qfam_live _ _ HQ)). }
    - rewrite E5 in S.
      refine (fld_g XF Hxs pool hd k k st0 m m1 _ _ _ 156 160 Hp Hk Hk (PK.vm_depth st0 H0) _ _ _ HG S _);
        [ | cbn [size_chunk]; lia | exact I | exact (OF.flg_st G pool m m1 _ k 5 _ S ltac:(cbn [size_chunk]; lia) ltac:(lia) (fun E => ltac:(discriminate E)) (fun E => ltac:(exfalso; lia))) ].
      split; [ lia | split; [ lia | ] ]. intros off e A _ _. exact A.
    - rewrite E42 in S. exact (K42 m st w m1 Hnw HG Hst HQ Hw Ho E42 S).
    - refine (fld_win_g XF Hxs pool hd k st0 m m1 _ (byte2 w) _ Hp Hk H0 Hf _ _ HG S _ (OF.nvel _ _ HQ)); [ wf_side | wf_side | f1_side HG Hst HQ Hw Ho S ].
  Qed.

  (* PARENT_BIT_CLEAR: the store into the PARENT's field 22 (a window).
     The parent is a whole slot: obj_w's par_ok (clause 1) makes slot k's
     non-NULL parentObj a slot_v *)
  Lemma pbc_g : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.pbc_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs Hxr pool hd k st0 Hp Hk H0 m st w po a old m1 HG Hst _ Hw Ho Lp Hpo _ _ Lo S.
    pose proof HG as ((_ & _ & _ & _ & _ & How) & _).
    pose proof How as (pool' & la & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-.
    destruct (OW.ow_par _ _ _ _ _ _ _ _ _ _ _ _ C) as (P1 & _).
    unfold OW.O_PARENT in P1.
    pose proof (Hxr pool hd k m Hp Hk (proj2 (proj2 HG)) la rs S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) as Hkr.
    destruct (P1 k Hkr) as [Lz | (j & Hj & Lj)]; rewrite Lp in *; [ discriminate Lz | ].
    unfold OW.slot_v in Lj. assert (Ej : Ptrofs.repr po = Ptrofs.repr (j * OW.OSZ))
      by exact (f_equal (fun ov => match ov with Some (Vptr _ o) => o | _ => Ptrofs.zero end) Lj).
    assert (Epo : po = j * OW.OSZ).
    { apply (f_equal Ptrofs.unsigned) in Ej.
      rewrite !Ptrofs.unsigned_repr in Ej by (change Ptrofs.max_unsigned with 4294967295; unfold OW.OSZ, OW.NSLOT in *; lia).
      exact Ej. }
    subst po.
    assert (Hdnw := ObjFld.field_dn (byte2 w) (win_op st w Hst Hw ltac:(rewrite Ho; cbn [In]; repeat (first [ left; reflexivity | right ])))).
    refine (fld_g XF Hxs pool hd k j st0 m m1 _ _ _ (136 + 4 * byte2 w) (140 + 4 * byte2 w) Hp Hk Hj
              (PK.vm_depth st0 H0) Hdnw _ _ HG S _); [ cbn [size_chunk]; lia | exact I | ].
    (* FLG: the store clears bits of the parent's field *)
    destruct Hdnw as (F1 & F2 & _).
    refine (OF.flg_st G pool m m1 _ j (byte2 w) _ S ltac:(cbn [size_chunk]; lia) ltac:(lia) _ _).
    2: { destruct (OF.p51_word st w Hst Hw Ho) as (N1 & N2). intros [E | E]; [ destruct (N1 E) | destruct (N2 E) ]. }
    intros E F s Hs R. unfold OW.O_OFLAGS in *. rewrite E in Lo, S. change (136 + 4 * 1) with 140 in *.
    rewrite (OF.runs_st G pool m m1 _ j 1 _ s S ltac:(cbn [size_chunk]; lia) ltac:(lia)) in R.
    destruct (F s Hs R) as ((f0 & L0 & A0) & Fv). unfold OW.O_OFLAGS in L0. rewrite <- Z.add_assoc in Lo, S. change (136 + 4 * 1) with 140 in *.
    rewrite Lo in L0. injection L0 as <-. split.
    2: { intros Iv. specialize (Fv Iv). unfold OW.vel_at, OW.fin_at in *.
      rewrite !(Mem.load_store_other _ _ _ _ _ _ S) by (right; right; cbn [size_chunk]; lia). exact Fv. }
    eexists. split; [ exact (Mem.load_store_same _ _ _ _ _ _ S) | exact (OF.flg_clear _ _ _ A0) ].
  Qed.

  (* M21: PARENT_BIT_CLEAR's parent (BhvStep.par51_ok).  Every reachable
     0x33 word is a script of OW.pbc_ids (pbc_ids_ok, vm), st's family
     keeps that (Qfam_pbc), and obj_w's par_ok (clause 2) makes a listed
     slot running one of them have a slot parent: a whole slot (j), so k's
     own or 608 bytes away *)
  Lemma pbc_ids_ok : forallb (fun st => implb (opc st =? 51) (existsb (Pos.eqb (v_s st)) OW.pbc_ids)) vm_tab = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma par51_g : forall XF, xf_ring XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT ->
    BhvStep.par51_ok pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxr pool hd k st0 Hp Hk m st w (HP & HV & HX) Hst HQ Hw Ho.
    assert (Hpb : In (v_s st) OW.pbc_ids).
    { pose proof (proj1 (forallb_forall _ _) pbc_ids_ok st Hst) as A. cbn beta in A.
      unfold opc, w0 in A. rewrite Hw, Ho in A. change (51 =? 51) with true in A. cbn [implb] in A.
      apply existsb_exists in A as (x & Hx & Ex). apply Pos.eqb_eq in Ex. rewrite Ex. exact Hx. }
    apply (ObjFamily.Qfam_pbc (v_s st0) st HQ) in Hpb.
    pose proof HP as (_ & _ & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-.
    pose proof (Hxr pool hd k m Hp Hk HX la rs S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) as Hkr.
    destruct (OW.ow_par _ _ _ _ _ _ _ _ _ _ _ _ C) as (_ & P2).
    destruct (P2 k (v_s st0) Hkr Hpb (proj2 (runs_Vo lp pool k m st0 (v_s st0) HV) eq_refl)) as (j & Hj & Lj).
    exists (j * OW.OSZ). unfold OW.O_PARENT, OW.slot_v in Lj.
    split; [ exact Lj | ]. unfold OW.OSZ, OW.NSLOT in *. split; [ lia | ].
    destruct (Z.lt_trichotomy j k) as [L | [-> | L]]; [ right; left; lia | left; reflexivity | right; right; lia ].
  Qed.

  (* 2026-12-24: BEGIN's reads (BhvStep.begin_ok).  Slot k is listed (xf_ring),
     so obj_w's bhv_w (ow_bhv) makes its oBehavior a live script's block at
     offset 0: that block's word 0 loads (scr_ok), so the pointer is valid;
     the BH3 scripts BEGIN compares it with load their word 0 (bh3_ok) and
     are no live script (bhv_ids_n3), so none is that block *)
  Notation ld_vp := CtrLoop.ld_vp.

  Lemma begin_g : forall XF, xf_ring XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT ->
    BhvStep.begin_ok lp pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxr pool hd k st0 Hp Hk m st w (HP & _ & HX) _ _ _ _.
    pose proof HP as (_ & _ & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-.
    pose proof (Hxr pool hd k m Hp Hk HX la rs S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) as Hkr.
    destruct (OW.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ C) as (B & B3).
    destruct (B k Hkr) as (id & Hid & b & Hb & L).
    destruct (OW.bhv_ids_ok id Hid) as (Hs & n & Hn).
    destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C id b 0%nat _ Hb Hs Hn) as (v & Lv & _).
    exists b, Ptrofs.zero. split; [ exact L | split; [ exact (ld_vp m b v Lv) | ] ].
    intros id3 H3. apply OW.bh3_three in H3. destruct (B3 id3 H3) as (b3 & v3 & Hb3 & L3 & _).
    exists b3. split; [ exact Hb3 | split; [ | exact (ld_vp m b3 v3 L3) ] ].
    exact (SNE _ _ _ _ Hb3 Hb (OW.bhv_ids_n3 id id3 Hid H3)).
  Qed.

  (* M21: LOAD_ANIMATIONS (BhvStep.la_keep).  Every reachable 0x27 word
     stores at field 38 (oAnimations, a census window: no clause reads
     it), and its script is a behavior_data global (la_ops_ok, vm).  The
     store is a pointer, the address of the symbol the script's next word
     names; MWF_real's R7 asks that block be SafeB.  It is: the script's
     block is SafeB (HSafeB_scr), obj_w's scr_ok makes its word i+1 hold
     that very pointer, and R7 chases SafeB through a SafeB block's loads.
     The window store then keeps the ghost (ObjFld, Pv := that block) *)
  Lemma la_ops_ok : forallb (fun st => implb (opc st =? 39)
      ((byte2 (w0 st) =? 38)
       && match (prog_defmap behavior_data.prog) ! (v_s st) with Some _ => true | None => false end)) vm_tab = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma la_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.la_keep lp pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 m st w ta oa bt m1 HG Hst _ Hw Ho Hn Hbt S.
    pose proof (proj1 (forallb_forall _ _) la_ops_ok st Hst) as A. cbv beta in A.
    unfold opc, w0 in A. rewrite Hw, Ho in A. change (39 =? 39) with true in A. cbn [implb] in A.
    apply andb_prop in A as (E38 & Dm). apply Z.eqb_eq in E38.
    destruct ((prog_defmap behavior_data.prog) ! (v_s st)) as [gd |] eqn:Hdm; [ clear Dm | discriminate Dm ].
    destruct (SymbolicLinking.linkorder_resolves_symbol lp behavior_data.prog _ _ (linked12_LO_behavior_data lp H12) Hdm)
      as (bs & Hbs).
    pose proof (pc_of_P _ (proj1 HG)) as ((_ & _ & M) & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    assert (Hin : In (v_s st) (map v_s vm_tab)) by (apply in_map; exact Hst).
    destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C (v_s st) bs (v_i st + 1)%nat _ Hbs Hin Hn) as (v & Lv & Iv).
    cbn [OW.init_val] in Iv. destruct Iv as (bt' & Hbt' & ->).
    rewrite Hbt in Hbt'. injection Hbt' as <-.
    assert (Sbs : SafeB bs) by (apply HSafeB_scr; exists (v_s st); split; [ exact Hin | exact Hbs ]).
    assert (Hlt : (v_i st + 1 < List.length (words (v_s st)))%nat)
      by (apply nth_error_Some; rewrite Hn; discriminate).
    pose proof (proj1 (BhvStep.st_facts st Hst)) as Hl4.
    assert (Sbt : SafeB bt).
    { apply (mwf_real_chase_step lp bm bc oc0 SafeB m bs (Ptrofs.repr (4 * Z.of_nat (v_i st + 1)%nat)) bt oa M Sbs).
      cbn [Mem.loadv]. change Mptr with Mint32.
      rewrite Ptrofs.unsigned_repr; [ exact Lv | ].
      change Ptrofs.max_unsigned with 4294967295. lia. }
    rewrite E38 in S.
    apply (fld_gP (fun b => b = bt) (fun b (E : b = bt) => eq_ind_r SafeB Sbt E)
             (fun b (E : b = bt) => ex_intro (fun id => Genv.find_symbol G id = Some b) ta (eq_ind_r (fun x => Genv.find_symbol G ta = Some x) Hbt E))
             XF Hxs pool hd k k st0 m m1 Mint32 (k * OW.OSZ + 136 + 4 * 38) (Vptr bt oa) (136 + 4 * 38) (140 + 4 * 38)
             Hp Hk Hk (PK.vm_depth st0 H0) (ObjFld.field_dn 38 ltac:(wf_side)));
      [ cbn [size_chunk]; lia | reflexivity | exact HG | exact S
      | exact (OF.flg_st G pool m m1 _ k 38 _ S ltac:(cbn [size_chunk]; lia) ltac:(lia) (fun E => ltac:(discriminate E)) (fun E => ltac:(exfalso; lia))) ].
  Qed.

  (* M22: LOAD_COLLISION_DATA (BhvStep.lcd_keep).  Every reachable 0x2A
     word is bhvCannonClosed's (next word &cannon_lid collision, offset 0)
     or bhvExclamationBox's (&exclamation_box_outline collision, offset
     0), its script a behavior_data global (lcd_ops_ok, vm).  The stored
     pointer is SafeB as la_g's (R7 chases it out of the SafeB script
     block) and is exactly the slot's own mesh, so obj_w's coll_set holds
     after; LcdKeep.lcd_pc does the rest *)
  Lemma lcd_ops_ok : forallb (fun st => implb (opc st =? 42)
      (match (prog_defmap behavior_data.prog) ! (v_s st) with Some _ => true | None => false end
       && match nth_error (words (v_s st)) (v_i st + 1)%nat with
          | Some (Init_addrof id o) =>
              Z.eqb (Ptrofs.unsigned o) 0
              && ((Pos.eqb (v_s st) OW.LIDS && Pos.eqb id OW.LIDM) || (Pos.eqb (v_s st) OW.BOXS && Pos.eqb id OW.BOXM))
          | _ => false end)) vm_tab = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma lcd_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.lcd_keep lp pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 m st w ta oa bt m1 (HP & HV & HX) Hst HQ Hw Ho Hn Hbt S.
    pose proof (proj1 (forallb_forall _ _) lcd_ops_ok st Hst) as A. cbv beta in A.
    unfold opc, w0 in A. rewrite Hw, Ho in A. change (42 =? 42) with true in A. cbn [implb] in A.
    apply andb_prop in A as (Dm & A). rewrite Hn in A.
    apply andb_prop in A as (Eo & Ec). apply Z.eqb_eq in Eo.
    assert (Eoa : oa = Ptrofs.zero) by (rewrite <- (Ptrofs.repr_unsigned oa), Eo; reflexivity).
    subst oa.
    destruct ((prog_defmap behavior_data.prog) ! (v_s st)) as [gd |] eqn:Hdm; [ clear Dm | discriminate Dm ].
    destruct (SymbolicLinking.linkorder_resolves_symbol lp behavior_data.prog _ _ (linked12_LO_behavior_data lp H12) Hdm)
      as (bs & Hbs).
    pose proof (pc_of_P _ HP) as Hpc.
    pose proof Hpc as ((_ & _ & M) & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    assert (Hin : In (v_s st) (map v_s vm_tab)) by (apply in_map; exact Hst).
    destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C (v_s st) bs (v_i st + 1)%nat _ Hbs Hin Hn) as (v & Lv & Iv).
    cbn [OW.init_val] in Iv. destruct Iv as (bt' & Hbt' & ->).
    rewrite Hbt in Hbt'. injection Hbt' as <-.
    assert (Sbs : SafeB bs) by (apply HSafeB_scr; exists (v_s st); split; [ exact Hin | exact Hbs ]).
    assert (Hlt : (v_i st + 1 < List.length (words (v_s st)))%nat)
      by (apply nth_error_Some; rewrite Hn; discriminate).
    pose proof (proj1 (BhvStep.st_facts st Hst)) as Hl4.
    assert (Sbt : SafeB bt).
    { apply (mwf_real_chase_step lp bm bc oc0 SafeB m bs (Ptrofs.repr (4 * Z.of_nat (v_i st + 1)%nat)) bt Ptrofs.zero M Sbs).
      cbn [Mem.loadv]. change Mptr with Mint32.
      rewrite Ptrofs.unsigned_repr; [ exact Lv | ].
      change Ptrofs.max_unsigned with 4294967295. lia. }
    assert (S' : Mem.store Mint32 m pool (k * OW.OSZ + OW.O_COLL) (Vptr bt Ptrofs.zero) = Some m1) by exact S.
    (* the command cell is off the store: slot k runs what it ran *)
    assert (Rk : forall x, OW.runs G pool m1 k x = OW.runs G pool m k x).
    { intros x. apply runs_ld. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S'). right.
      unfold OW.O_CMD, OW.O_COLL. cbn [size_chunk]. lia. }
    assert (Lm1 : Mem.load Mint32 m1 pool (k * OW.OSZ + OW.O_COLL) = Some (Vptr bt Ptrofs.zero))
      by exact (Mem.load_store_same _ _ _ _ _ _ S').
    (* coll_set at k: the stored pointer is the slot's own mesh *)
    assert (Hcp : OW.coll_set G pool m1 k).
    { assert (RL : forall s b o, Genv.find_symbol G s = Some b ->
                Mem.load Mint32 m1 pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o) -> v_s st0 = s).
      { intros s b o Hs L. apply (runs_Vo lp pool k m st0 s HV). rewrite <- Rk.
        unfold OW.runs. rewrite ld32_load, L. unfold OW.sym_is. rewrite Hs. apply Pos.eqb_refl. }
      split; intros b o Hs L _; pose proof (RL _ _ _ Hs L) as R; clear Hs L;
        exists bt; (split; [ | exact Lm1 ]).
      - apply (proj2 (ObjFamily.Qfam_id (v_s st0) st OW.BOXS ltac:(left; reflexivity) HQ)) in R.
        rewrite R in Ec. change (Pos.eqb OW.BOXS OW.LIDS) with false in Ec. rewrite Pos.eqb_refl in Ec.
        cbn [andb orb] in Ec. apply Pos.eqb_eq in Ec. subst ta. exact Hbt.
      - apply (proj2 (ObjFamily.Qfam_id (v_s st0) st OW.LIDS ltac:(right; left; reflexivity) HQ)) in R.
        rewrite R, Pos.eqb_refl in Ec. cbn [andb orb] in Ec.
        destruct (Pos.eqb ta OW.LIDM) eqn:E; [ apply Pos.eqb_eq in E; subst ta; exact Hbt | ].
        change (Pos.eqb OW.LIDS OW.BOXS) with false in Ec. discriminate Ec. }
    pose proof (LcdKeep.lcd_pc lp bm Hbm_sym bc oc0 SafeB Hbc_sym pool k Hp Hk m m1 (Vptr bt Ptrofs.zero) (fun b => b = bt)
                  (fun b (E : b = bt) => eq_ind_r SafeB Sbt E)
                  (fun b (E : b = bt) => ex_intro (fun id => Genv.find_symbol G id = Some b) ta
                                          (eq_ind_r (fun x => Genv.find_symbol G ta = Some x) Hbt E))
                  (eq_refl bt) S' Hpc Hcp) as Hpc1.
    assert (HP1 : Pobjl m1) by exact (P_of_pc _ Hpc1).
    split; [ exact HP1 | split ].
    - apply (vo_unch lp pool (k * OW.OSZ) m m1 st0 (PK.vm_depth st0 H0)); [ | exact HV ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S'). intros z Hz' (_ & Hz2).
      cbn [size_chunk] in Hz'. unfold OW.O_CMD, OW.O_COLL in *. lia.
    - apply (Hxs pool hd k m m1 Hp HP HP1); [ | | | | exact HX ].
      + intros la' Sl. apply rings_link.
        * intros j _. rewrite !ld32_load.
          split; apply (Mem.load_store_other _ _ _ _ _ _ S'); right;
            unfold OW.O_PREV, OW.O_NEXT, OW.OSZ, OW.O_COLL in *; cbn [size_chunk]; lia.
        * intros z. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S'). left.
          apply (SNE _ _ _ _ Sl Hp); idne.
      + intros j. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S'). right.
        unfold OW.OSZ, OW.O_CMD, OW.O_COLL in *. cbn [size_chunk]. lia.
      + apply tsa_ld. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S'). left. apply (SNE _ _ _ _ Sb Hp); idne.
      + exact (StepFree.sfr_store lp bm m m1 _ _ pool _ _ (proj1 (proj2 HP)) Hp eq_refl S').
  Qed.

  (* ---- M24 (TyPosKeep): a non-pointer store into slot k's interact type
     (a WMotR type, not POLE, CANNON_BASE exactly at bhvCannon) or into its
     position (slot k runs no special script, no bhvRedCoin) keeps the
     ghost ---- *)
  Lemma tp_gp : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0 m m1 ch v z0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    v_s st0 <> OW.MARIOS -> ~ In (v_s st0) OW.sink_ids -> size_chunk ch = 4 -> BhvStep.cvok (fun _ => False) ch v ->
    (exists tv, z0 = k * OW.OSZ + 304 /\ ch = Mint32 /\ v = Vint tv
       /\ In (Int.unsigned tv) WMotRWorld.wmotr_interact_types /\ Int.unsigned tv <> WMotRWorld.INTERACT_POLE
       /\ (Int.unsigned tv = WMotRWorld.INTERACT_CANNON_BASE <-> v_s st0 = OW.CANS)
       /\ (Int.unsigned tv = WMotRWorld.INTERACT_TEXT -> v_s st0 = OW.TEXTS))
    \/ (((k * OW.OSZ + 160 <= z0 /\ z0 + 4 <= k * OW.OSZ + 172) \/ z0 = k * OW.OSZ + 236)
        /\ ~ In (v_s st0) OW.sp_scripts /\ v_s st0 <> OW.REDS) ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store ch m pool z0 v = Some m1 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros XF Hxs Hxr pool hd k st0 m m1 ch v z0 Hp Hk H0 Nm Nsk Hch Hv Hc (HP & HV & HX) S.
    assert (Rf : forall x, x <> v_s st0 -> OW.runs G pool m k x = false).
    { intros x N. destruct (OW.runs G pool m k x) eqn:E; [ | reflexivity ].
      exfalso. apply N. symmetry. exact (proj1 (runs_Vo lp pool k m st0 x HV) E). }
    assert (Hz : z0 = k * OW.OSZ + 304 \/ (k * OW.OSZ + 160 <= z0 /\ z0 + 4 <= k * OW.OSZ + 172) \/ z0 = k * OW.OSZ + 236)
      by (destruct Hc as [(tv & E & _) | (E & _)]; [ left | right ]; exact E).
    assert (Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
              OW.rings m pool la = Some rs -> In k (concat rs))
      by (intros la rs Sl Hr; exact (Hxr pool hd k m Hp Hk HX la rs Sl Hr)).
    assert (HP1 : Pobjl m1).
    { apply P_of_pc.
      apply (TyPosKeep.tp_pc lp bm Hbm_sym bc oc0 SafeB Hbc_sym pool k Hp Hk m m1 ch v Hch Hv z0 Hz S
               (pc_of_P _ HP) (Rf OW.MARIOS (fun E => Nm (eq_sym E))) Hring
               (fun s Hs => Rf s (fun E => Nsk (eq_ind s (fun x => In x OW.sink_ids) Hs _ E)))).
      destruct Hc as [(tv & E1 & E2 & E3 & Hin & Np & Ec & Tx) | (E & Ns & Nr)]; [ left | right ].
      - exists tv. split; [ exact E1 | split; [ exact E2 | split; [ exact E3 | split; [ exact Hin | split; [ exact Np | ] ] ] ] ].
        split; [ rewrite Ec; symmetry; exact (runs_Vo lp pool k m st0 OW.CANS HV) | ].
        intros E. exact (proj2 (runs_Vo lp pool k m st0 OW.TEXTS HV) (Tx E)).
      - split; [ exact E | split; [ | exact (Rf OW.REDS (fun E1 => Nr (eq_sym E1))) ] ].
        intros s Hs. apply Rf. intros E1. apply Ns. rewrite <- E1. exact Hs. }
    clear Hc Rf.
    split; [ exact HP1 | split ].
    - apply (vo_unch lp pool (k * OW.OSZ) m m1 st0 (PK.vm_depth st0 H0)); [ | exact HV ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros z Hz' (_ & Hz2).
      rewrite Hch in Hz'. unfold OW.O_CMD in *. lia.
    - apply (Hxs pool hd k m m1 Hp HP HP1); [ | | | | exact HX ].
      + intros la Sl. apply rings_link.
        * intros j _. rewrite !ld32_load.
          split; apply (Mem.load_store_other _ _ _ _ _ _ S); right; rewrite Hch;
            unfold OW.O_PREV, OW.O_NEXT, OW.OSZ in *; cbn [size_chunk]; lia.
        * intros z. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). left.
          apply (SNE _ _ _ _ Sl Hp); idne.
      + intros j. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Hch.
        unfold OW.OSZ, OW.O_CMD in *. cbn [size_chunk]. lia.
      + apply tsa_ld. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. apply (SNE _ _ _ _ Sb Hp); idne.
      + exact (StepFree.sfr_store lp bm m m1 _ _ pool _ _ (proj1 (proj2 HP)) Hp eq_refl S).
  Qed.

  (* a type-writing word of st (TyPosKeep.ty_ok_b), carried to st0 by the family *)
  Lemma ty_gp : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0 st m m1 i,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    ObjFamily.Qfam (v_s st0) st -> TyPosKeep.ty_ok_b (v_s st) (Int.unsigned i) = true ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store Mint32 m pool (k * OW.OSZ + 136 + 4 * 42) (Vint i) = Some m1 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros XF Hxs Hxr pool hd k st0 st m m1 i Hp Hk H0 HQ Hty HG S.
    destruct (TyPosKeep.ty_ok _ _ Hty) as (Nm & Hin & Np & Ec & Tx).
    apply (tp_gp XF Hxs Hxr pool hd k st0 m m1 Mint32 (Vint i) (k * OW.OSZ + 136 + 4 * 42) Hp Hk H0);
      [ | exact (ObjFamily.Qfam_ns0 _ _ HQ) | reflexivity | exact I | left | exact HG | exact S ].
    - intros E. apply Nm. apply (ObjFamily.Qfam_tab (v_s st0) st OW.MARIOS); [ right; right; left; reflexivity | exact HQ | exact E ].
    - exists i. split; [ lia | split; [ reflexivity | split; [ reflexivity | split; [ exact Hin | split; [ exact Np | ] ] ] ] ].
      split; [ rewrite Ec; exact (ObjFamily.Qfam_id2 (v_s st0) st OW.CANS ltac:(right; left; reflexivity) HQ) | ].
      intros E. exact (proj1 (ObjFamily.Qfam_id2 (v_s st0) st OW.TEXTS ltac:(right; right; left; reflexivity) HQ) (Tx E)).
  Qed.

  Lemma set42_g : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    ObjRows.set42_keep lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k).
  Proof.
    intros XF Hxs Hxr pool hd k st0 Hp Hk H0 m st w m1 Hnw HG Hst HQ Hw Ho E S.
    exact (ty_gp XF Hxs Hxr pool hd k st0 st m m1 _ Hp Hk H0 HQ (TyPosKeep.set42_val st w Hst Hw Ho E Hnw) HG S).
  Qed.

  Lemma sit_g : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.sit_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs Hxr pool hd k st0 Hp Hk H0 m st w a m1 HG Hst HQ Hw Ho Ha S.
    exact (ty_gp XF Hxs Hxr pool hd k st0 st m m1 a Hp Hk H0 HQ
             (TyPosKeep.sit_val st w _ Hst (ObjFamily.Qfam_live _ _ HQ) Hw Ho Ha) HG S).
  Qed.

  (* a position-writing word of st: no special script, no bhvRedCoin *)
  Lemma pos_gp : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0 st w m m1 f,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab -> In st vm_tab ->
    ObjFamily.Qfam (v_s st0) st -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 13 \/ Z.shiftr w 24 = 31 ->
    ~ ObjInv.inP st ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store Mfloat32 m pool (k * OW.OSZ + 136 + 4 * byte2 w) (Vsingle f) = Some m1 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros XF Hxs Hxr pool hd k st0 st w m m1 f Hp Hk H0 Hst HQ Hw Ho Hnp HG S.
    destruct (TyPosKeep.pos_cls st w Hst Hw Ho Hnp) as (Hf & Ns & Nr).
    assert (Ns0 : ~ In (v_s st0) OW.sp_scripts)
      by (intros Hin; exact (Ns (proj2 (ObjFamily.Qfam_sp (v_s st0) st HQ) Hin))).
    apply (tp_gp XF Hxs Hxr pool hd k st0 m m1 Mfloat32 (Vsingle f) (k * OW.OSZ + 136 + 4 * byte2 w) Hp Hk H0);
      [ | exact (ObjFamily.Qfam_ns0 _ _ HQ) | reflexivity | exact I | right | exact HG | exact S ].
    - intros E. apply Ns0. rewrite E. exact TyPosKeep.mario_sp.
    - split; [ | split; [ exact Ns0 | ] ].
      + left. cbn [In] in Hf. lia.
      + intros E. apply Nr. apply (ObjFamily.Qfam_tab (v_s st0) st OW.REDS);
          [ right; right; right; left; reflexivity | exact HQ | exact E ].
  Qed.

  (* ADD_FLOAT outside bhvCannon's prologue (its window case: ObjRows.t_addf) *)
  Lemma addf_g : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.addf_keep pool (k * OW.OSZ) (ObjRows.GPc lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs Hxr pool hd k st0 Hp Hk H0 m st w old m1 (Hnp & HG) Hst HQ Hw Ho _ S l st' Hl Hin.
    split; [ intros Hp'; exact (Hnp (ObjInv.P_back st l st' Hst Hl Hin Hp')) | ].
    exact (pos_gp XF Hxs Hxr pool hd k st0 st w m m1 _ Hp Hk H0 Hst HQ Hw (or_introl Ho) Hnp HG S).
  Qed.

  Lemma sumf_g : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.sumf_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs Hxr pool hd k st0 Hp Hk H0 m st w a1 a2 m1 HG Hst HQ Hw Ho _ _ S.
    exact (pos_gp XF Hxs Hxr pool hd k st0 st w m m1 _ Hp Hk H0 Hst HQ Hw (or_intror Ho)
             (TyPosKeep.sumf_nP st w Hst Hw Ho) HG S).
  Qed.

  (* a store into slot k's home cells (356..368), slot k running a script
     other than bhvCannon: every slot's trajectory pin stays (slot k's is
     vacuous: its command points into its own script) *)
  Lemma kt_off : forall pool k st0 g ga ch z0 v, Mem.store ch g pool z0 v = Some ga ->
    k * OW.OSZ + 356 <= z0 -> z0 + size_chunk ch <= k * OW.OSZ + 368 ->
    v_s st0 <> OW.CANS -> BhvStep.Vo lp pool (k * OW.OSZ) g st0 ->
    forall k', OW.can_traj G pool g k' -> OW.can_traj G pool ga k'.
  Proof.
    intros pool k st0 g ga ch z0 v S A B Nc ((b0 & Hb0 & L0) & _) k' T. pose proof (size_chunk_pos ch).
    assert (Lo : forall ch' off, 0 <= off -> off + size_chunk ch' <= OW.OSZ ->
              (k' <> k \/ off + size_chunk ch' <= 356 \/ 368 <= off) ->
              Mem.load ch' ga pool (k' * OW.OSZ + off) = Mem.load ch' g pool (k' * OW.OSZ + off)).
    { intros ch' off C1 C2 C3. apply (Mem.load_store_other _ _ _ _ _ _ S). right.
      pose proof (size_chunk_pos ch'). unfold OW.OSZ in *.
      destruct (Z.lt_trichotomy k' k) as [L | [-> | L]]; [ left; nia | | right; nia ].
      destruct C3 as [C3 | [C3 | C3]]; [ exfalso; exact (C3 eq_refl) | left; lia | right; lia ]. }
    assert (Lc : OW.ld32 ga pool (k' * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (k' * OW.OSZ + OW.O_CMD)).
    { rewrite !ld32_load. apply Lo; unfold OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia. }
    destruct (Z.eq_dec k' k) as [-> | Nk].
    - intros b o Hb L'. exfalso. rewrite Lc, ld32_load, L0 in L'. injection L' as Eb _.
      apply Nc. rewrite Eb in Hb0. eapply Genv.genv_vars_inj; [ exact Hb0 | exact Hb ].
    - apply (OW.can_traj_eq G pool g ga k'); [ | exact Lc | exact T ].
      intros ch' off Hoff Hch. assert (Hs : size_chunk ch' = 4) by (destruct Hch as [-> | ->]; reflexivity).
      apply Lo; [ | | left; exact Nk ]; unfold OW.traj_offs in Hoff; cbn [In] in Hoff; try rewrite Hs;
        destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]];
        unfold WMotRWorld.O_POSX, WMotRWorld.O_POSY, WMotRWorld.O_POSZ, OW.O_ACTION, OW.O_PREVACT, OW.O_TIMER,
          OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, WMotRWorld.RAW_OFF, OW.OSZ; lia.
  Qed.

  (* the same store keeps every slot's lid row (OW.LID_ROW): slot k's
     command is its own script's; the lid's only at or before word 4
     (cursor <= 16), where the row reads oPos, not oHome *)
  Lemma kl_off : forall pool k st0 g ga ch z0 v, Mem.store ch g pool z0 v = Some ga ->
    k * OW.OSZ + 356 <= z0 -> z0 + size_chunk ch <= k * OW.OSZ + 368 ->
    (v_s st0 = OW.LIDS -> (v_i st0 <= 4)%nat) -> BhvStep.Vo lp pool (k * OW.OSZ) g st0 ->
    forall k', OW.lid_at G pool g k' -> OW.lid_at G pool ga k'.
  Proof.
    intros pool k st0 g ga ch z0 v S A B L0 ((b0 & Hb0 & Lc0) & _) k' T. pose proof (size_chunk_pos ch).
    assert (Lo : forall ch' off, 0 <= off -> off + size_chunk ch' <= OW.OSZ ->
              (k' <> k \/ off + size_chunk ch' <= 356 \/ 368 <= off) ->
              Mem.load ch' ga pool (k' * OW.OSZ + off) = Mem.load ch' g pool (k' * OW.OSZ + off)).
    { intros ch' off C1 C2 C3. apply (Mem.load_store_other _ _ _ _ _ _ S). right.
      pose proof (size_chunk_pos ch'). unfold OW.OSZ in *.
      destruct (Z.lt_trichotomy k' k) as [L | [-> | L]]; [ left; nia | | right; nia ].
      destruct C3 as [C3 | [C3 | C3]]; [ exfalso; exact (C3 eq_refl) | left; lia | right; lia ]. }
    assert (Lc : OW.ld32 ga pool (k' * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (k' * OW.OSZ + OW.O_CMD)).
    { rewrite !ld32_load. apply Lo; unfold OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia. }
    destruct (Z.eq_dec k' k) as [-> | Nk].
    - apply (OW.lid_at_pos G pool g ga k Lc); [ | | exact T ].
      + intros off Hoff. cbn [In] in Hoff. apply Lo;
          destruct Hoff as [<- | [<- | [<- | []]]];
          unfold WMotRWorld.O_POSX, WMotRWorld.O_POSY, WMotRWorld.O_POSZ, WMotRWorld.RAW_OFF, OW.OSZ;
          cbn [size_chunk]; lia.
      + intros b o Hb L'. rewrite ld32_load, Lc0 in L'. injection L' as Eb Eo. subst b0 o.
        assert (El : v_s st0 = OW.LIDS) by (eapply Genv.genv_vars_inj; [ exact Hb0 | exact Hb ]).
        pose proof (L0 El) as H4. unfold OW.LID_OFF.
        assert (U4 : Ptrofs.unsigned (Ptrofs.repr (4 * Z.of_nat (v_i st0))) <= 16)
          by (rewrite Ptrofs.unsigned_repr; [ lia | change Ptrofs.max_unsigned with 4294967295; lia ]).
        exact U4.
    - apply (OW.lid_at_eq G pool g ga k' Lc); [ | exact T ].
      intros c Hc. unfold OW.lid_cells in Hc. cbn [In] in Hc.
      apply Lo; [ | | left; exact Nk ];
        destruct Hc as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; cbn [fst snd size_chunk];
        unfold WMotRWorld.O_POSX, WMotRWorld.O_POSY, WMotRWorld.O_POSZ, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ,
          WMotRWorld.RAW_OFF, OW.OSZ; lia.
  Qed.

  (* SET_HOME outside the cannon (the cannon's: ObjAnchor.home8); the
     lid's, from an update started at or before it (INV_k's lid clause) *)
  Lemma home_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab -> v_s st0 <> OW.CANS ->
    (v_s st0 = OW.LIDS -> (v_i st0 <= 4)%nat) ->
    BhvStep.home_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 Nc L0 m st w f1 f2 f3 m1 m2 m3 HG _ _ _ _ _ S1 _ S2 _ S3 l st' _ _.
    pose proof (PK.vm_depth st0 H0) as Hd.
    assert (Hdn : 136 <= 356 /\ 356 <= 368 <= 460
     /\ forall off e, (e <= 156 \/ 160 <= off) -> (e <= 400 \/ 404 <= off) -> FieldWin.ucl off e ->
          e <= 356 \/ 368 <= off).
    { split; [ lia | split; [ lia | ] ]. intros off e _ _ Hu. unfold FieldWin.ucl in Hu. lia. }
    assert (Hst : forall g ga i v, ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) g -> 55 <= i <= 57 ->
              Mem.store Mfloat32 g pool (k * OW.OSZ + 136 + 4 * i) v = Some ga ->
              ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) ga).
    { intros g ga i v HGg Hi S.
      exact (fld_gt XF Hxs pool hd k k st0 g ga Mfloat32 (k * OW.OSZ + 136 + 4 * i) v 356 368 Hp Hk Hk Hd Hdn
               ltac:(right; lia) ltac:(cbn [size_chunk]; lia) I HGg S
               (kt_off pool k st0 g ga Mfloat32 (k * OW.OSZ + 136 + 4 * i) v S ltac:(lia) ltac:(cbn [size_chunk]; lia) Nc (proj1 (proj2 HGg)))
               (kl_off pool k st0 g ga Mfloat32 (k * OW.OSZ + 136 + 4 * i) v S ltac:(lia) ltac:(cbn [size_chunk]; lia) L0 (proj1 (proj2 HGg)))
               (OF.flg_st G pool g ga _ k i v S ltac:(cbn [size_chunk]; lia) ltac:(lia) (fun E => ltac:(exfalso; lia)) (fun E => ltac:(exfalso; lia)))). }
    exact (Hst _ _ 57 _ (Hst _ _ 56 _ (Hst _ _ 55 _ HG ltac:(lia) S1) ltac:(lia) S2) ltac:(lia) S3).
  Qed.

  Lemma phys_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.phys_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 m st w z1 z2 z3 m1 m2 m3 m4 m5 m6 HG _ HQ _ _ _ _ _ S1 S2 S3 S4 S5 S6.
    refine (fld_win_g XF Hxs pool hd k st0 m5 m6 _ 59 _ Hp Hk H0 _ _ _ _ S6 (fun E => ltac:(discriminate E)) (OF.nvel _ _ HQ)); [ wf_side | wf_side | wf_side | ].
    refine (fld_win_g XF Hxs pool hd k st0 m4 m5 _ 58 _ Hp Hk H0 _ _ _ _ S5 (fun E => ltac:(discriminate E)) (OF.nvel _ _ HQ)); [ wf_side | wf_side | wf_side | ].
    refine (fld_win_g XF Hxs pool hd k st0 m3 m4 _ 41 _ Hp Hk H0 _ _ _ _ S4 (fun E => ltac:(discriminate E)) (OF.nvel _ _ HQ)); [ wf_side | wf_side | wf_side | ].
    refine (fld_win_g XF Hxs pool hd k st0 m2 m3 _ 52 _ Hp Hk H0 _ _ _ _ S3 (fun E => ltac:(discriminate E)) (OF.nvel _ _ HQ)); [ wf_side | wf_side | wf_side | ].
    refine (fld_win_g XF Hxs pool hd k st0 m1 m2 _ 23 _ Hp Hk H0 _ _ _ _ S2 (fun E => ltac:(discriminate E)) (OF.nvel _ _ HQ)); [ wf_side | wf_side | wf_side | ].
    refine (fld_win_g XF Hxs pool hd k st0 m m1 _ 40 _ Hp Hk H0 _ _ _ HG S1 (fun E => ltac:(discriminate E)) (OF.nvel _ _ HQ)); [ wf_side | wf_side | wf_side ].
  Qed.

  (* ---- SCALE (2026-11-09): three f32 stores into slot k's header.gfx.scale
     (bytes 44..56).  obj_w reads no header byte there; PhiW reads them for
     Mario's object only, and slot k is not Mario's: Mario's slot runs a
     bhvMario state (ow_mvm), the family keeps bhvMario (Qfam_mario), and no
     reachable bhvMario state is a SCALE word (vm, scl_ops_ok) ---- *)
  Lemma fld_lo_gP : forall (Pv : block -> Prop), (forall b, Pv b -> SafeB b) ->
    forall XF, xf_st XF -> forall pool hd k st0 m m1 ch z0 v d n,
    (forall gp, ClosedMem.closed_by gp m -> (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
       forall b, Pv b -> gp b <> None) ->
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT ->
    (List.length (v_k st0) <= 8)%nat -> 16 <= d /\ d <= n <= 96 ->
    (forall gmo km, Genv.find_symbol G OLP._gMarioObject = Some gmo ->
       Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool km) -> km <> k) ->
    k * OW.OSZ + d <= z0 /\ z0 + size_chunk ch <= k * OW.OSZ + n ->
    (* 2026-12-28 (ObjWorld.fix_ok, P9): not a red coin's scale[1] *)
    (OW.runs G pool m k OW.REDS = false \/ n <= OW.O_SCALEY \/ OW.O_SCALEY + 4 <= d) ->
    BhvStep.cvok Pv ch v ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store ch m pool z0 v = Some m1 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros Pv PS XF Hxs pool hd k st0 m m1 ch z0 v d n PG Hp Hk Hd Hdn Hnm Hz Hsc Hv (HP & HV & HX) S.
    pose proof (pc_of_P _ HP) as Hpc.
    assert (HP1 : Pobjl m1) by (apply P_of_pc; eapply ObjFldLo.fld_pc_lo; eassumption).
    split; [ exact HP1 | split ].
    - apply (vo_unch lp pool (k * OW.OSZ) m m1 st0 Hd); [ | exact HV ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros z Hz' (_ & Hz2).
      destruct Hdn as (D1 & D2). cbn [size_chunk] in Hz'. pose proof (size_chunk_pos ch).
      unfold OW.O_CMD, OW.OSZ, OW.NSLOT in *. lia.
    - apply (Hxs pool hd k m m1 Hp HP HP1); [ | | | | exact HX ].
      + intros la Sl. eapply ObjFldLo.fld_rings_lo; try eassumption. apply (SNE _ _ _ _ Sl Hp); idne.
      + intros j. rewrite !ld32_load. eapply ObjFldLo.fld_vm_lo; try eassumption; unfold OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia.
      + apply tsa_ld. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. apply (SNE _ _ _ _ Sb Hp); idne.
      + exact (StepFree.sfr_store lp bm m m1 _ _ pool _ _ (proj1 (proj2 HP)) Hp eq_refl S).
  Qed.

  Lemma fld_lo_g : forall XF, xf_st XF -> forall pool hd k st0 m m1 ch z0 v d n,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT ->
    (List.length (v_k st0) <= 8)%nat -> 16 <= d /\ d <= n <= 96 ->
    (forall gmo km, Genv.find_symbol G OLP._gMarioObject = Some gmo ->
       Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool km) -> km <> k) ->
    k * OW.OSZ + d <= z0 /\ z0 + size_chunk ch <= k * OW.OSZ + n ->
    (* 2026-12-28 (ObjWorld.fix_ok, P9): not a red coin's scale[1] *)
    (OW.runs G pool m k OW.REDS = false \/ n <= OW.O_SCALEY \/ OW.O_SCALEY + 4 <= d) ->
    BhvStep.cvok (fun _ => False) ch v ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m ->
    Mem.store ch m pool z0 v = Some m1 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) m1.
  Proof.
    intros XF Hxs pool hd k st0 m m1 ch z0 v d n.
    exact (fld_lo_gP (fun _ => False) (fun b F => False_ind _ F) XF Hxs pool hd k st0 m m1 ch z0 v d n
             (fun _ _ _ b F => False_ind _ F)).
  Qed.

  (* PERF TRAP: stated inline (see BhvStep.chk42_ok) *)
  Lemma scl_ops_ok :
    forallb (fun st => implb (opc st =? 50) (negb (Pos.eqb (v_s st) ObjFamily.MARIO))) vm_tab = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma not_mario_slot : forall pool k st0 st w m,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT ->
    In st vm_tab -> ObjFamily.Qfam (v_s st0) st ->
    word_at (v_s st) (v_i st) = Some w -> v_s st <> ObjFamily.MARIO ->
    Pobjl m -> BhvStep.Vo lp pool (k * OW.OSZ) m st0 ->
    forall gmo km, Genv.find_symbol G OLP._gMarioObject = Some gmo ->
      Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool km) -> km <> k.
  Proof.
    intros pool k st0 st w m Hp Hk Hst HQ Hw Ho HP HV gmo km Hgmo L E. subst km.
    pose proof HP as (_ & _ & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-. rewrite Hgmo in S5. injection S5 as <-.
    destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k Hk L) as (stM & _ & EM & (b & Hb & Lb) & _).
    destruct HV as ((b0 & Hb0 & L0) & _).
    rewrite Lb in L0. injection L0 as <- _.
    assert (E0 : v_s st0 = ObjFamily.MARIO).
    { unfold ObjFamily.MARIO. rewrite <- EM. eapply Genv.genv_vars_inj; [ exact Hb0 | exact Hb ]. }
    exact (Ho (ObjFamily.Qfam_mario (v_s st0) st HQ E0)).
  Qed.

  Lemma scl_nm : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 50 ->
    v_s st <> ObjFamily.MARIO.
  Proof.
    intros st w Hst Hw Ho Es. pose proof scl_ops_ok as A. rewrite forallb_forall in A. specialize (A st Hst).
    unfold opc, w0 in A. rewrite Hw, Ho, Es, Pos.eqb_refl in A. discriminate A.
  Qed.

  (* ... nor a bhvRedCoin state (P9: a red coin's scale[1] stays 1.0f) *)
  Lemma scl_ops_red :
    forallb (fun st => implb (opc st =? 50) (negb (Pos.eqb (v_s st) OW.REDS))) vm_tab = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma scl_nr : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 50 ->
    v_s st <> OW.REDS.
  Proof.
    intros st w Hst Hw Ho Es. pose proof scl_ops_red as A. rewrite forallb_forall in A. specialize (A st Hst).
    unfold opc, w0 in A. rewrite Hw, Ho, Es, Pos.eqb_refl in A. discriminate A.
  Qed.
  Lemma not_red_slot : forall pool k st0 st m, ObjFamily.Qfam (v_s st0) st -> v_s st <> OW.REDS ->
    BhvStep.Vo lp pool (k * OW.OSZ) m st0 -> OW.runs G pool m k OW.REDS = false.
  Proof.
    intros pool k st0 st m HQ Ho HV. destruct HV as ((b0 & Hb0 & L0) & _).
    unfold OW.runs, OW.ld32. rewrite OW.CM.load_eq, L0. unfold OW.sym_is.
    destruct (Genv.find_symbol G OW.REDS) as [b' |] eqn:E; [ | reflexivity ].
    destruct (Pos.eqb b0 b') eqn:Eb; [ | reflexivity ]. apply Pos.eqb_eq in Eb. subst b'. exfalso. apply Ho.
    apply (ObjFamily.Qfam_tab (v_s st0) st OW.REDS); [ unfold OW.tab_scripts; right; right; right; left; reflexivity | exact HQ | ].
    exact (Genv.genv_vars_inj G _ _ Hb0 E).
  Qed.

  Lemma scale_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    BhvStep.scale_keep pool (k * OW.OSZ) (fun _ : vst => ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k))
      (ObjFamily.Qfam (v_s st0)).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 m st w m1 m2 m3 HG Hst HQ Hw Ho S1 S2 S3.
    pose proof (PK.vm_depth st0 H0) as Hd.
    pose proof (not_mario_slot pool k st0 st w m Hp Hk Hst HQ Hw (scl_nm st w Hst Hw Ho) (proj1 HG) (proj1 (proj2 HG))) as NM.
    assert (NMk : forall mm, (forall gmo, Genv.find_symbol G OLP._gMarioObject = Some gmo ->
                    Mem.load Mint32 mm gmo 0 = Mem.load Mint32 m gmo 0) ->
              forall gmo km, Genv.find_symbol G OLP._gMarioObject = Some gmo ->
                Mem.load Mint32 mm gmo 0 = Some (OW.slot_v pool km) -> km <> k).
    { intros mm E gmo km Hg L. rewrite (E gmo Hg) in L. exact (NM gmo km Hg L). }
    assert (Ngp : forall gmo, Genv.find_symbol G OLP._gMarioObject = Some gmo -> gmo <> pool)
      by (intros gmo Hg; apply (SNE _ _ _ _ Hg Hp); idne).
    pose proof (fun mm (H : ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) mm) =>
      not_red_slot pool k st0 st mm HQ (scl_nr st w Hst Hw Ho) (proj1 (proj2 H))) as NR.
    assert (HG1 := fld_lo_g XF Hxs pool hd k st0 m m1 Mfloat32 (k * OW.OSZ + 44 + 4 * 0) _ 44 56 Hp Hk Hd ltac:(lia) NM
                     ltac:(cbn [size_chunk]; lia) (or_introl (NR m HG)) I HG S1).
    assert (HG2 := fld_lo_g XF Hxs pool hd k st0 m1 m2 Mfloat32 (k * OW.OSZ + 44 + 4 * 1) _ 44 56 Hp Hk Hd ltac:(lia)
                     (NMk m1 (fun gmo Hg => Mem.load_store_other _ _ _ _ _ _ S1 _ _ _ (or_introl (Ngp gmo Hg))))
                     ltac:(cbn [size_chunk]; lia) (or_introl (NR m1 HG1)) I HG1 S2).
    exact (fld_lo_g XF Hxs pool hd k st0 m2 m3 Mfloat32 (k * OW.OSZ + 44 + 4 * 2) _ 44 56 Hp Hk Hd ltac:(lia)
             (NMk m2 (fun gmo Hg => eq_trans (Mem.load_store_other _ _ _ _ _ _ S2 _ _ _ (or_introl (Ngp gmo Hg)))
                                             (Mem.load_store_other _ _ _ _ _ _ S1 _ _ _ (or_introl (Ngp gmo Hg)))))
             ltac:(cbn [size_chunk]; lia) (or_introl (NR m2 HG2)) I HG2 S3).
  Qed.

  (* ---- M25: the rows dropped from ObjRows.rest_keeps (rest_done) ---- *)
  (* the spawns' entry facts at INV_k: the rings, the free list, the graph
     links and gObjectLists read cells inv_g0's memory shares with m; slot k
     is a ring member by the ghost fact (xf_ring) *)
  Lemma pre_g : forall XF, xf_ring XF -> forall go pool bcc hd k st0 nb0 m st la fl gol,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G BS._gCurBhvCommand = Some bcc ->
    0 <= k < OW.NSLOT ->
    INV go pool (k * OW.OSZ) bcc st0 nb0 (XF hd pool k) st m ->
    Genv.find_symbol G OLP._gObjectListArray = Some la -> Genv.find_symbol G OLP._gFreeObjectList = Some fl ->
    Genv.find_symbol G OLP._gObjectLists = Some gol ->
    exists rs fs kc, OW.rings m pool la = Some rs /\ OW.free_list m pool fl = Some fs
      /\ NoDup (concat rs ++ fs) /\ OW.gfx_ok G pool m
      /\ Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero)
      /\ k * OW.OSZ = kc * OW.OSZ /\ In kc (concat rs).
  Proof.
    intros XF Hxr go pool bcc hd k st0 nb0 m st la fl gol Hp Hbcc Hk HI Hla Hfl Hgol.
    destruct (RestKeep.inv_g0 lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 (XF hd pool k) st m HI)
      as (g0 & HP & HX & U).
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la' & fl' & gol' & gmo & sdp & gdi & rs & fs
      & S1 & S2 & S3 & S4 & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-. rewrite Hla in S2. injection S2 as <-.
    rewrite Hfl in S3. injection S3 as <-. rewrite Hgol in S4. injection S4 as <-.
    assert (Hbp : pool <> bcc) by (apply (SNE _ _ _ _ Hp Hbcc); idne).
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    (* a graph / list link cell of a slot *)
    assert (LP : forall j z, 0 <= j < OW.NSLOT -> 0 <= z -> z + 4 <= 104 ->
              Mem.load Mint32 m pool (j * OW.OSZ + z) = Mem.load Mint32 g0 pool (j * OW.OSZ + z)).
    { intros j z Hj Z0 Z1. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sym_valid_P g0 _ _ HP Hp)).
      intros i Hi. cbn [size_chunk] in Hi.
      clear - Hbp Hj Z0 Z1 Hi. unfold BhvStep.Pfr, RestKeep.Rx, ObjInv.Rc, ObjInv.Rt, OW.O_CMD, OW.O_STK, OW.O_TIMER, OW.O_PREVACT, WMotRWorld.RAW_OFF, OW.OSZ, OW.NSLOT in *.
      split; [ split; [ exact Hbp | intros (_ & H); lia ] | intros [(_ & H) | (_ & H)]; lia ]. }
    assert (LS : forall id b, Genv.find_symbol G id = Some b -> b <> pool -> b <> bcc ->
              forall z, Mem.load Mint32 m b z = Mem.load Mint32 g0 b z)
      by (intros id b Hs N1 N2 z; exact (RestKeep.ld_off pool (k * OW.OSZ) bcc g0 m b U (sym_valid_P g0 _ _ HP Hs) N1 N2 Mint32 z)).
    exists rs, fs, k. split; [ | split; [ | split; [ | split; [ | split; [ | split; [ reflexivity | ] ] ] ] ] ].
    - rewrite <- Hr. apply rings_link.
      + intros j Hj. rewrite !ld32_load. split; apply LP; try exact Hj; unfold OW.O_PREV, OW.O_NEXT; lia.
      + intros z. rewrite !ld32_load. apply (LS _ _ Hla); [ apply (SNE _ _ _ _ Hla Hp); idne | apply (SNE _ _ _ _ Hla Hbcc); idne ].
    - rewrite <- (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C). apply free_link.
      + intros j Hj. rewrite !ld32_load. apply LP; try exact Hj; unfold OW.O_NEXT; lia.
      + intros z. rewrite !ld32_load. apply (LS _ _ Hfl); [ apply (SNE _ _ _ _ Hfl Hp); idne | apply (SNE _ _ _ _ Hfl Hbcc); idne ].
    - exact (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)).
    - intros bpg Hb. destruct (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C bpg Hb) as (A & B). split.
      + intros j Hj. destruct (A j Hj) as (A1 & A2 & A3).
        rewrite !LP by (try exact Hj; unfold OW.G_PAR, OW.G_PREV, OW.G_NEXT; lia). exact (conj A1 (conj A2 A3)).
      + rewrite (LS _ _ Hb); [ exact B | apply (SNE _ _ _ _ Hb Hp); idne | apply (SNE _ _ _ _ Hb Hbcc); idne ].
    - rewrite (LS _ _ Hgol); [ exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C) | apply (SNE _ _ _ _ Hgol Hp); idne
                             | apply (SNE _ _ _ _ Hgol Hbcc); idne ].
    - exact (Hxr pool hd k g0 Hp Hk HX la rs Hla Hr).
  Qed.

  (* ANIMATE's four stores at the ghost: animInfo is header bytes 56..76 of
     a slot that is not Mario's (RestKeep.an_cls) *)
  Lemma an_g : forall XF, xf_st XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    RestKeep.an_ghost lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k).
  Proof.
    intros XF Hxs pool hd k st0 Hp Hk H0 g st w va v1 v3 ga gb gc gd HG Hst HQ Hw Ho Hva S1 S2 S3 S4.
    pose proof (PK.vm_depth st0 H0) as Hd.
    pose proof (not_mario_slot pool k st0 st w g Hp Hk Hst HQ Hw (proj1 (RestKeep.an_cls st w Hst Hw Ho))
                  (proj1 HG) (proj1 (proj2 HG))) as NM.
    assert (Ngp : forall gmo, Genv.find_symbol G OLP._gMarioObject = Some gmo -> gmo <> pool)
      by (intros gmo Hg; apply (SNE _ _ _ _ Hg Hp); idne).
    assert (NMs : forall mm mm' ch z v, Mem.store ch mm pool z v = Some mm' ->
              (forall gmo km, Genv.find_symbol G OLP._gMarioObject = Some gmo ->
                Mem.load Mint32 mm gmo 0 = Some (OW.slot_v pool km) -> km <> k) ->
              forall gmo km, Genv.find_symbol G OLP._gMarioObject = Some gmo ->
                Mem.load Mint32 mm' gmo 0 = Some (OW.slot_v pool km) -> km <> k).
    { intros mm mm' ch z v S N gmo km Hg L.
      rewrite (Mem.load_store_other _ _ _ _ _ _ S _ _ _ (or_introl (Ngp gmo Hg))) in L. exact (N gmo km Hg L). }
    pose proof (NMs _ _ _ _ _ S1 NM) as NM1. pose proof (NMs _ _ _ _ _ S2 NM1) as NM2. pose proof (NMs _ _ _ _ _ S3 NM2) as NM3.
    assert (SY : forall A : Prop, A \/ 76 <= OW.O_SCALEY \/ OW.O_SCALEY + 4 <= 56) by (intros A; right; right; unfold OW.O_SCALEY; lia).
    assert (HG1 := fld_lo_gP (RestKeep.Pan lp SafeB g) (fun b H => proj1 H) XF Hxs pool hd k st0 g ga Mint32 (k * OW.OSZ + 56 + 4) va 56 76
                     (fun gp Hc Hs b H => proj2 H gp Hc Hs) Hp Hk Hd ltac:(lia) NM ltac:(cbn [size_chunk]; lia) (SY _) Hva HG S1).
    assert (HG2 := fld_lo_g XF Hxs pool hd k st0 ga gb Mint16signed (k * OW.OSZ + 56 + 8) v1 56 76 Hp Hk Hd ltac:(lia) NM1
                     ltac:(cbn [size_chunk]; lia) (SY _) I HG1 S2).
    assert (HG3 := fld_lo_g XF Hxs pool hd k st0 gb gc Mint32 (k * OW.OSZ + 56 + 16) (Vint Int.zero) 56 76 Hp Hk Hd ltac:(lia) NM2
                     ltac:(cbn [size_chunk]; lia) (SY _) I HG2 S3).
    exact (fld_lo_g XF Hxs pool hd k st0 gc gd Mint16signed (k * OW.OSZ + 56 + 2) v3 56 76 Hp Hk Hd ltac:(lia) NM3
             ltac:(cbn [size_chunk]; lia) (SY _) I HG3 S4).
  Qed.

  (* int stores into find_floor's statics *)
  Lemma ffs_ids : forall id, In id FloorList.ff_statics ->
    ClearKeep.gs_ok id = true /\ existsb (Pos.eqb id) PK.ow_ids = false
    /\ existsb (Pos.eqb id) (map v_s vm_tab ++ ObjWorld.BH3) = false
    /\ existsb (Pos.eqb id) [OLP._gObjectPool; OLP._gObjectListArray; surface_load._gTimeStopState] = false
    /\ existsb (Pos.eqb id) StepFree.sfr_ids = false.
  Proof.
    assert (A : forallb (fun id => ClearKeep.gs_ok id && negb (existsb (Pos.eqb id) PK.ow_ids)
                  && negb (existsb (Pos.eqb id) (map v_s vm_tab ++ ObjWorld.BH3))
                  && negb (existsb (Pos.eqb id) [OLP._gObjectPool; OLP._gObjectListArray; surface_load._gTimeStopState])
                  && negb (existsb (Pos.eqb id) StepFree.sfr_ids))
                  FloorList.ff_statics = true) by (vm_compute; reflexivity).
    intros id Hin. pose proof (proj1 (forallb_forall _ _) A id Hin) as B. cbv beta in B.
    apply andb_prop in B as [B B5]. apply andb_prop in B as [B B4]. apply andb_prop in B as [B B3]. apply andb_prop in B as [B1 B2].
    apply negb_true_iff in B2, B3, B4, B5. exact (conj B1 (conj B2 (conj B3 (conj B4 B5)))).
  Qed.

  Lemma ss_gp : forall XF, xf_st XF -> forall pool hd k st0 g g1,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> In st0 vm_tab ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) g -> FfhGhost.ss G g g1 ->
    ObjRows.GP lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k) g1.
  Proof.
    intros XF Hxs pool hd k st0 g g1 Hp H0 HG C.
    induction C as [| g1 id b ch i g2 _ IH Hin Hs S]; [ exact HG | ].
    destruct IH as (HP & HV & HX). destruct (ffs_ids id Hin) as (N1 & N2 & N3 & N4 & N5).
    cbn [existsb] in N4. apply orb_false_iff in N4 as (A1 & N4). apply orb_false_iff in N4 as (A2 & N4).
    apply orb_false_iff in N4 as (A3 & _).
    assert (NE : forall x bx, Genv.find_symbol G x = Some bx -> Pos.eqb id x = false -> bx <> b).
    { intros x bx Hx E. apply (SNE _ _ _ _ Hx Hs). intros ->. rewrite Pos.eqb_refl in E. discriminate E. }
    pose proof (NE _ _ Hp A1) as Hps.
    assert (HP1 : Pobjl g2).
    { apply P_of_pc. exact (ClearKeep.gstore_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 id b ch 0 i g1 g2
             Hs N1 N2 N3 S (pc_of_P _ HP)). }
    assert (LO : forall c x z, x <> b -> Mem.load c g2 x z = Mem.load c g1 x z)
      by (intros c x z N; exact (Mem.load_store_other _ _ _ _ _ _ S _ _ _ (or_introl N))).
    split; [ exact HP1 | split ].
    - apply (vo_unch lp pool (k * OW.OSZ) g1 g2 st0 (PK.vm_depth st0 H0)); [ | exact HV ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros z _ (E & _). exact (Hps (eq_sym E)).
    - apply (Hxs pool hd k g1 g2 Hp HP HP1); [ | | | | exact HX ].
      + intros la Sl. apply rings_link.
        * intros j _. rewrite !ld32_load. split; apply LO; exact Hps.
        * intros z. rewrite !ld32_load. apply LO. exact (NE _ _ Sl A2).
      + intros j. rewrite !ld32_load. apply LO. exact Hps.
      + apply tsa_ld. intros x Sx. apply LO. exact (NE _ _ Sx A3).
      + exact (StepFree.sfr_ld lp bm g1 g2 (proj1 (proj2 HP)) (fun x z _ Kb => LO Mint32 x z (StepFree.kb_ne G _ b Hs N5 x Kb))).
  Qed.

  (* DROP_TO_FLOOR at the ghost: the statics, then oPosY and oMoveFlags of a
     slot running no special script and not bhvRedCoin (RestKeep.dtf_cls) *)
  Lemma dtf_g : forall XF, xf_st XF -> xf_ring XF -> forall pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    RestKeep.dtf_ghost lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k).
  Proof.
    intros XF Hxs Hxr pool hd k st0 Hp Hk H0 g st w g1 h fl i g2 g3 HG Hst HQ Hw Ho Hss S1 _ S2.
    destruct (RestKeep.dtf_cls st w Hst Hw Ho) as (Ns & Nr).
    assert (Ns0 : ~ In (v_s st0) OW.sp_scripts)
      by (intros Hin; exact (Ns (proj2 (ObjFamily.Qfam_sp (v_s st0) st HQ) Hin))).
    assert (Nr0 : v_s st0 <> OW.REDS)
      by (intros E; exact (Nr (proj2 (ObjFamily.Qfam_tab (v_s st0) st OW.REDS ltac:(right; right; right; left; reflexivity) HQ) E))).
    assert (Nm : v_s st0 <> OW.MARIOS) by (intros E; apply Ns0; rewrite E; exact TyPosKeep.mario_sp).
    pose proof (ss_gp XF Hxs pool hd k st0 g g1 Hp H0 HG Hss) as HG1.
    assert (Z1 : k * OW.OSZ + 160 <= k * OW.OSZ + 136 + 4 * 7 /\ k * OW.OSZ + 136 + 4 * 7 + 4 <= k * OW.OSZ + 172) by lia.
    assert (Z2 : k * OW.OSZ + 136 + 4 * 25 = k * OW.OSZ + 236) by lia.
    assert (HG2 := tp_gp XF Hxs Hxr pool hd k st0 g1 g2 Mfloat32 (Vsingle h) (k * OW.OSZ + 136 + 4 * 7) Hp Hk H0 Nm (ObjFamily.Qfam_ns0 _ _ HQ) eq_refl I
                     (or_intror (conj (or_introl Z1) (conj Ns0 Nr0))) HG1 S1).
    exact (tp_gp XF Hxs Hxr pool hd k st0 g2 g3 Mint32 (Vint i) (k * OW.OSZ + 136 + 4 * 25) Hp Hk H0 Nm (ObjFamily.Qfam_ns0 _ _ HQ) eq_refl I
             (or_intror (conj (or_intror Z2) (conj Ns0 Nr0))) HG2 S2).
  Qed.

  Lemma rest_g : forall XF, xf_st XF -> xf_ring XF -> xf_spawn XF -> forall go pool bcc sb hd k st0 nb0,
    Genv.find_symbol G BS._gCurrentObject = Some go -> Genv.find_symbol G OLP._gObjectPool = Some pool ->
    Genv.find_symbol G BS._gCurBhvCommand = Some bcc -> Genv.find_symbol G BS._gRandomSeed16 = Some sb ->
    pool <> go -> bcc <> pool -> 0 <= k < OW.NSLOT -> In st0 vm_tab ->
    ObjRows.rest_done lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc sb st0 nb0 (XF hd pool k).
  Proof.
    intros XF Hxs Hxr Hxp go pool bcc sb hd k st0 nb0 Hgo Hp Hbcc Hsb Hpg Hbp Hk H0.
    assert (Hoc : 0 <= k * OW.OSZ <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    pose proof (fun g la rs HXg Sl R => Hxr pool hd k g Hp Hk HXg la rs Sl R) as Hin.
    pose proof (fun g g1 U HV => vo_unch lp pool (k * OW.OSZ) g g1 st0 (PK.vm_depth st0 H0) U HV) as HVo.
    split; [ exact (SpawnRow.sc_k lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs go pool bcc sb k Hgo Hp Hbcc Hsb Hk
                      st0 nb0 (XF hd pool k) (Hxp pool hd k Hp Hk) Hin HVo) | ].
    split; [ exact (SpawnRow.wd_k lp pool (k * OW.OSZ) bcc sb st0 _) | ].
    split; [ exact (SpawnRow.wd_free_k lp pool st0 _) | ].
    split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
    - intros m st w la fl gol HI Hst HQ Hw Ho Sl Sf Sg.
      destruct (pre_g XF Hxr go pool bcc hd k st0 nb0 m st la fl gol Hp Hbcc Hk HI Sl Sf Sg)
        as (rs & fs & kc & R & F & N & Gx & L & Ek & Ik).
      assert (E : kc = k) by (unfold OW.OSZ in Ek; lia). subst kc.
      exists rs, fs, k.
      exact (conj R (conj F (conj N (conj Gx (conj L (conj Ek (conj Ik
        (SpawnRow.pre_full lp bm bc oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 (XF hd pool k)
           m st w 28 la rs (or_introl eq_refl) HI Hst HQ Hw Ho Sl R)))))))).
    - intros m st w la fl gol HI _ _ _ _. exact (pre_g XF Hxr go pool bcc hd k st0 nb0 m st la fl gol Hp Hbcc Hk HI).
    - exact (RestKeep.wd_dp_k lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc Hbcc Hp st0 nb0 (XF hd pool k)).
    - apply (RestKeep.t_an lp bm bc oc0 SafeB HSafeB_scr go pool (k * OW.OSZ) bcc Hbcc Hp Hpg Hbp Hoc st0 nb0 (XF hd pool k)).
      exact (an_g XF Hxs pool hd k st0 Hp Hk H0).
    - exact (RestKeep.dtf_ff_k lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc Hbcc Hp st0 nb0 (XF hd pool k)).
    - apply (RestKeep.t_dtf lp H12 bm bc oc0 SafeB go pool (k * OW.OSZ) bcc Hgo Hbcc Hp Hpg Hbp Hoc st0 nb0 (XF hd pool k)).
      exact (dtf_g XF Hxs Hxr pool hd k st0 Hp Hk H0).
  Qed.

  (* the ghost fact survives a change confined to gMarioStates' block
     (NativeDone.pole_keep's HXbm: the pole's push stores Mario's pos[0] /
     pos[2]): xf_st, the pool, the list heads and gTimeStopState unchanged *)
  Lemma xf_bm : forall XF, xf_st XF -> forall pool hd k, Genv.find_symbol G OLP._gObjectPool = Some pool ->
    forall g g1, Pobjl g -> Pobjl g1 -> Mem.unchanged_on (fun b _ => b <> bm) g g1 -> XF hd pool k g -> XF hd pool k g1.
  Proof.
    intros XF Hxs pool hd k Hp g g1 HP HP1 U HX.
    assert (Hpb : pool <> bm) by (apply (SNE _ _ _ _ Hp Hbm_sym); idne).
    assert (LP : forall z, OW.ld32 g1 pool z = OW.ld32 g pool z).
    { intros z. rewrite !ld32_load. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sym_valid_P g _ _ HP Hp)).
      intros; exact Hpb. }
    apply (Hxs pool hd k g g1 Hp HP HP1); [ | intros j; exact (LP _) | | | exact HX ].
    - intros la Sl. apply rings_link; [ intros j _; split; apply LP | ].
      assert (Hlb : la <> bm) by (apply (SNE _ _ _ _ Sl Hbm_sym); idne).
      intros z. rewrite !ld32_load. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sym_valid_P g _ _ HP Sl)).
      intros; exact Hlb.
    - unfold OW.tsa.
      match goal with |- match Genv.find_symbol ?ge ?id with _ => _ end = _ =>
        destruct (Genv.find_symbol ge id) as [bt |] eqn:Et; [ | reflexivity ] end.
      assert (Htb : bt <> bm) by (apply (SNE _ _ _ _ Et Hbm_sym); idne).
      rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sym_valid_P g _ _ HP Et)); [ reflexivity | intros; exact Htb ].
    - exact (StepFree.sfr_unch lp bm g g1 _ (proj1 (proj2 HP)) U (fun b _ _ Kb => StepFree.kb_ne G _ bm Hbm_sym eq_refl b Kb)).
  Qed.

  (* ---- cur_obj_update on slot k: entry, cou_real, exit ---- *)
  (* 2026-12-25: a bulk native at a generic state (GsfrKeep) *)
  Lemma gsfr_g : forall XF, xf_st XF -> xf_ring XF -> xf_ter XF -> forall go pool hd k st0,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT ->
    ObjRows.gsfr_keep lp bm bc oc0 SafeB go pool (k * OW.OSZ) st0 (XF hd pool k).
  Proof.
    intros XF Hxs Hxr Hxt go pool hd k st0 Hp Hk g g1 st (HP & HV & HX) Hst HQ Hgen U NV Hav Hnb.
    assert (Hin : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs ->
              In k (concat rs) /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])))
      by (intros la rs Sl R; exact (conj (Hxr pool hd k g Hp Hk HX la rs Sl R)
                                         (fun Pf => Hxt Pf pool hd k g Hp Hk HX la rs Sl R))).
    assert (HP1 : Pobjl g1) by exact (GsfrKeep.gsfr_pc lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv
      go pool k st0 st Hp Hk g g1 HP HV Hin HQ Hgen U NV Hav Hnb).
    split; [ exact HP1 | ].
    refine (Hxs pool hd k g g1 Hp HP HP1 _ _ _ _ HX).
    - exact (GsfrKeep.rings1 lp go pool k st Hp Hk g g1 U Hav Hnb).
    - exact (GsfrKeep.cmd1 lp go pool k st Hk g g1 U Hav Hnb).
    - exact (GsfrKeep.tsa1 lp go pool k Hp g g1 U Hnb).
    - exact (GsfrKeep.sfr1 lp go pool k Hp g g1 U Hnb bm (proj1 (proj2 HP))).
  Qed.

  (* slot k runs none of TurnTab.tn_list *)
  Definition nt_at (pool : block) (k : Z) (m : mem) : Prop :=
    forall id, In id TurnTab.tn_list -> OW.runs G pool m k id = false.
  Lemma nt_at_ld : forall pool k m m1,
    (forall j, OW.ld32 m1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 m pool (j * OW.OSZ + OW.O_CMD)) ->
    nt_at pool k m -> nt_at pool k m1.
  Proof. intros pool k m m1 C H id Hi. rewrite (runs_ld G pool m m1 k id (C k)). exact (H id Hi). Qed.
  Lemma nt_at_tn : forall pool k m st, nt_at pool k m -> BhvStep.Vo lp pool (k * OW.OSZ) m st -> TurnTab.tn (v_s st) = false.
  Proof.
    intros pool k m st H ((b & Sb & L) & _). destruct (TurnTab.tn (v_s st)) eqn:T; [ exfalso | reflexivity ].
    pose proof (H _ (proj1 (TurnTab.tn_in _) T)) as R. unfold OW.runs in R. rewrite ld32_load, L in R.
    unfold OW.sym_is in R. rewrite Sb, Pos.eqb_refl in R. discriminate R.
  Qed.

  Theorem cou_step_g : forall XF XO, xf_cou XF XO -> xf_st XF -> xf_ring XF -> xf_ter XF -> xf_mix XF -> xf_spawn XF -> xf_nr9 XF -> cou_keeps_g XF ->
    forall ls go pool hd k m t m' vr,
      Genv.find_symbol G BS._gCurrentObject = Some go -> Genv.find_symbol G OLP._gObjectPool = Some pool ->
      0 <= k < OW.NSLOT -> Pobjl m -> XR ls hd pool k m -> nt_at pool k m -> XF hd pool k m -> BhvStep.cur go pool (k * OW.OSZ) m ->
      eval_funcall function_entry2 G m (Internal BS.f_cur_obj_update) [] t m' vr ->
      Pobjl m' /\ XO hd pool k m'.
  Proof.
    intros XF XO Hxc Hxs Hxr Hxt Hxm Hxp Hxn K ls go pool hd k m t m' vr Hgo Hp Hk HP HX Hnt HF Hc Hev.
    destruct dm_bcc as (gd1 & D1). destruct dm_sb as (gd2 & D2).
    destruct (linkorder_resolves_symbol lp BS.prog _ _ (linked12_LO_behavior_script lp H12) D1) as (bcc & Hbcc).
    destruct (linkorder_resolves_symbol lp BS.prog _ _ (linked12_LO_behavior_script lp H12) D2) as (sb & Hsb).
    assert (Hpg : pool <> go) by (apply (SNE _ _ _ _ Hp Hgo); idne).
    assert (Hbp : bcc <> pool) by (apply (SNE _ _ _ _ Hbcc Hp); idne).
    assert (Hbg : bcc <> go) by (apply (SNE _ _ _ _ Hbcc Hgo); idne).
    assert (Hsp : sb <> pool) by (apply (SNE _ _ _ _ Hsb Hp); idne).
    assert (Hsg : sb <> go) by (apply (SNE _ _ _ _ Hsb Hgo); idne).
    assert (Hps : forall st b, In st vm_tab -> Genv.find_symbol G (v_s st) = Some b -> b <> pool).
    { intros st b Hst Hs. destruct (ObjExit.scr_ids_ne (v_s st) (in_map v_s vm_tab st Hst)) as (_ & N2).
      exact (SNE _ _ _ _ Hs Hp N2). }
    assert (Hoc : 0 <= k * OW.OSZ <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    (* slot k's start state: obj_w's VM clause; its script is live (ow_script) *)
    pose proof HX as ((pool' & la & rs & i & k' & (Sp & Sl & (fl & gol & gmo & sdp & gdi & fs & S3 & S4 & S5 & S6 & S7 & C))
                       & Hi & Ehd & Hk' & Ev) & _).
    rewrite Hp in Sp. injection Sp as <-.
    assert (Hpl : pool <> la) by (apply (SNE _ _ _ _ Hp Sl); idne).
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    assert (Ek : k' = k).
    { pose proof (ObjLoop.ring_k m pool la rs i k' Hr Hi Hk') as Rk'.
      assert (Eo : Ptrofs.repr (k * OW.OSZ) = Ptrofs.repr (k' * OW.OSZ)) by (unfold OW.slot_v in Ev; congruence).
      assert (U1 : Ptrofs.unsigned (Ptrofs.repr (k * OW.OSZ)) = k * OW.OSZ)
        by (apply Ptrofs.unsigned_repr; rewrite BhvStep.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
      assert (U2 : Ptrofs.unsigned (Ptrofs.repr (k' * OW.OSZ)) = k' * OW.OSZ)
        by (apply Ptrofs.unsigned_repr; rewrite BhvStep.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
      rewrite Eo, U2 in U1. unfold OW.OSZ in U1. lia. }
    subst k'.
    assert (Hkc : In k (concat rs)).
    { destruct (proj1 (ObjRing.rings_iff pool m la rs Hpl) Hr) as (Hlen & _).
      apply (UnloadRows.in_nth_concat rs i k); [ rewrite Hlen; exact Hi | exact Hk' ]. }
    destruct (BhvStep.vm_ok_Vo lp pool (k * OW.OSZ) m k eq_refl (OW.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ C k Hkc))
      as (st0 & Hst0 & HV0).
    pose proof (nt_at_tn pool k m st0 Hnt HV0) as Ntn.
    assert (HQ0 : ObjFamily.Qfam (v_s st0) st0).
    { apply (ObjFamily.Qfam_start (v_s st0) st0 eq_refl); [ | exact (TurnTab.tn_nsink _ Ntn) ].
      destruct (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ C k Hkc) as (id & b & o & Hid & Hb & Lb).
      pose proof HV0 as ((b0 & Hb0 & L0) & _).
      rewrite Lb in L0. injection L0 as Eb _. subst b0.
      assert (Ei : v_s st0 = id) by (eapply Genv.genv_vars_inj; [ exact Hb0 | exact Hb ]). rewrite Ei. exact Hid. }
    pose proof (K go pool bcc sb hd k st0 (Mem.nextblock m) Hgo Hp Hbcc Hsb Hk Hst0 Ntn) as RK.
    (* the code after it (PostKeep, PROVED 2026-12-25 from obj_w's FLG) *)
    pose proof (PostKeep.post_keep_flg lp H12 Hsq bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 HSafeB_scr HSafeB_gsv go pool bcc k
                  Hgo Hp Hbcc Hk st0 (Mem.nextblock m) (XF hd pool k) Hst0 (ObjFamily.Qfam_ns0 _ _ HQ0)
                  (fun g la rs HXg Sl R => conj (Hxr pool hd k g Hp Hk HXg la rs Sl R)
                     (fun Pf => Hxt Pf pool hd k g Hp Hk HXg la rs Sl R))
                  (fun g g1 HPg HPg1 => Hxs pool hd k g g1 Hp HPg HPg1)) as KPOST.
    (* the code before the script loop (PreKeep, PROVED 2026-12-25) *)
    pose proof (PreKeep.pre_keep_pf lp H12 Hsq bm Hbm_sym bc oc0 SafeB Hbc_sym go pool bcc k Hgo Hp Hk Hpg Hbp st0 (Mem.nextblock m)
                  (XF hd pool k) Hst0 (ObjFamily.Qfam_ns0 _ _ HQ0)
                  (fun g la rs HXg => Hxr pool hd k g Hp Hk HXg la rs)
                  (fun g g1 HPg HPg1 => Hxs pool hd k g g1 Hp HPg HPg1)) as KPRE.
    pose proof (ObjRows.ghost_keeps_of lp bm bc oc0 SafeB go pool (k * OW.OSZ) sb st0 (XF hd pool k)
                  (set_g XF Hxs pool hd k st0 Hp Hk Hst0 (set42_g XF Hxs Hxr pool hd k st0 Hp Hk Hst0))
                  (bb_g XF Hxs pool hd k st0 Hp Hk Hst0) (dr_g XF Hxs pool hd k st0 Hp Hk Hst0)
                  (setf_g XF Hxs pool hd k st0 Hp Hk Hst0) (addi_g XF Hxs pool hd k st0 Hp Hk Hst0)
                  (ori_g XF Hxs pool hd k st0 Hp Hk Hst0) (atex_g XF Hxs pool hd k st0 Hp Hk Hst0)
                  (pbc_g XF Hxs Hxr pool hd k st0 Hp Hk Hst0)
                  (home_g XF Hxs pool hd k st0 Hp Hk Hst0) (phys_g XF Hxs pool hd k st0 Hp Hk Hst0)
                  (scale_g XF Hxs pool hd k st0 Hp Hk Hst0) (deact_g XF Hxs pool hd k st0 Hp Hk Hst0)
                  (sir_g XF Hxs pool hd k st0 sb Hp Hsb Hk Hst0) (srf_g XF Hxs pool hd k st0 sb Hp Hsb Hk Hst0)
                  (sri_g XF Hxs pool hd k st0 sb Hp Hsb Hk Hst0)
                  (hb_g XF Hxs Hxr pool hd k st0 Hp Hk Hst0 (hbm_g XF Hxs Hxr pool hd k st0 Hp Hk Hst0))
                  (par51_g XF Hxr pool hd k st0 Hp Hk) (la_g XF Hxs pool hd k st0 Hp Hk Hst0)
                  (hbo_g XF Hxs Hxr pool hd k st0 Hp Hk Hst0) (lcd_g XF Hxs pool hd k st0 Hp Hk Hst0)
                  (addf_g XF Hxs Hxr pool hd k st0 Hp Hk Hst0) (sumf_g XF Hxs Hxr pool hd k st0 Hp Hk Hst0)
                  (sit_g XF Hxs Hxr pool hd k st0 Hp Hk Hst0)
                  (begin_g XF Hxr pool hd k st0 Hp Hk) (gsfr_g XF Hxs Hxr Hxt go pool hd k st0 Hp Hk)) as GK.
    (* the same keeps at start state s8: the re-anchored ghost's (ObjRows.gk_8) *)
    pose proof (ObjRows.ghost_keeps_of lp bm bc oc0 SafeB go pool (k * OW.OSZ) sb ObjInv.s8 (XF hd pool k)
                  (set_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab (set42_g XF Hxs Hxr pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab))
                  (bb_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab) (dr_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (setf_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab) (addi_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (ori_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab) (atex_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (pbc_g XF Hxs Hxr pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (fun N _ => False_ind _ (N eq_refl)) (phys_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (scale_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (deact_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (sir_g XF Hxs pool hd k ObjInv.s8 sb Hp Hsb Hk ObjInv.s8_tab)
                  (srf_g XF Hxs pool hd k ObjInv.s8 sb Hp Hsb Hk ObjInv.s8_tab)
                  (sri_g XF Hxs pool hd k ObjInv.s8 sb Hp Hsb Hk ObjInv.s8_tab)
                  (hb_g XF Hxs Hxr pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab (hbm_g XF Hxs Hxr pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab))
                  (par51_g XF Hxr pool hd k ObjInv.s8 Hp Hk) (la_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (hbo_g XF Hxs Hxr pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (lcd_g XF Hxs pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (addf_g XF Hxs Hxr pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab) (sumf_g XF Hxs Hxr pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (sit_g XF Hxs Hxr pool hd k ObjInv.s8 Hp Hk ObjInv.s8_tab)
                  (begin_g XF Hxr pool hd k ObjInv.s8 Hp Hk) (gsfr_g XF Hxs Hxr Hxt go pool hd k ObjInv.s8 Hp Hk)) as GK8.
    (* the re-anchors (ObjAnchor, PROVED): at the cannon's word 6 (to sL),
       and at its SET_HOME (to s8) *)
    pose proof (ObjAnchor.anchor lp bm Hbm_sym bc oc0 SafeB Hbc_sym pool bcc k Hp HSafeB_scr Hk st0 (Mem.nextblock m)
                  (XF hd pool k) Hst0
                  (fun s0 s1 m0 m1 HQ HP0 HP1 V0 V1 R C T F Ps HX0 => Hxm pool hd k s0 s1 m0 m1 Hp Hk HQ HP0 HP1 V0 V1 R C T F Ps HX0)
                  (fun g HXg => Hxr pool hd k g Hp Hk HXg)) as ANC.
    pose proof (ObjAnchor.home8 lp bm Hbm_sym bc oc0 SafeB Hbc_sym pool bcc k Hp Hbcc HSafeB_scr (Mem.nextblock m)
                  (XF hd pool k)
                  (fun s0 s1 m0 m1 HQ HP0 HP1 V0 V1 R C T F Ps HX0 => Hxm pool hd k s0 s1 m0 m1 Hp Hk HQ HP0 HP1 V0 V1 R C T F Ps HX0)
                  (fun g HXg => Hxr pool hd k g Hp Hk HXg)) as HOME.
    (* a cannon's update never starts at word 14: obj_w's trajectory pin
       has no class for it (ObjWorld.ccls 56) *)
    assert (H14 : v_s st0 = OW.CANS -> v_i st0 <> 14%nat).
    { intros Ec E14. pose proof HV0 as ((b0 & Hb0 & L0) & _). rewrite Ec in Hb0. rewrite E14 in L0.
      destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k Hkc) as (_ & _ & _ & T & _).
      exact (T b0 _ Hb0 (eq_trans (ld32_load _ _ _) L0)). }
    pose proof (ObjInv.inve_entry lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k) m
                  eq_refl HP HV0 Hc HF H14) as HI.
    (* the lid's position at its ghost, while its update started at or
       before SET_HOME: obj_w's lid row (OW.LID_ROW) at the ghost's cursor *)
    assert (LIDP : ObjRows.lidp_keep lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 (XF hd pool k)).
    { intros g (HPg & HVg & HXg) El L4.
      pose proof HPg as (_ & _ & _ & _ & _ & How).
      destruct How as (pool' & la' & fl' & gol' & gmo' & sdp' & gdi' & rs' & fs' & S1' & S2' & _ & _ & _ & _ & _ & C').
      rewrite Hp in S1'. injection S1' as <-.
      pose proof (Hxr pool hd k g Hp Hk HXg la' rs' S2' (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C')) as Hkr.
      destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C' k Hkr) as (_ & _ & _ & _ & TB).
      pose proof HVg as ((bL & HbL & Lc) & _). rewrite El in HbL.
      refine (proj1 (OW.lid_at_off G pool g k bL _ (OW.tab_lid G pool g k TB) HbL (eq_trans (ld32_load _ _ _) Lc)) _).
      assert (U4 : Ptrofs.unsigned (Ptrofs.repr (4 * Z.of_nat (v_i st0))) <= 16)
        by (rewrite Ptrofs.unsigned_repr; [ lia | change Ptrofs.max_unsigned with 4294967295; lia ]).
      exact U4. }
    pose proof (ObjRows.rows_k lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc sb Hbcc Hp Hsb Hpg Hbp st0 (Mem.nextblock m)
                  (XF hd pool k) Hsg Hoc (PK.vm_depth st0 Hst0) Hst0 GK
                  (fun E => ObjRows.gk_8 lp bm bc oc0 SafeB go pool (k * OW.OSZ) sb st0 (XF hd pool k) E GK8) ANC HOME LIDP RK
                  (NativeVals.vals_k lp H12 Hsq bm bc oc0 SafeB HSafeB_scr HSafeB_gsv go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k) Hgo Hp Hbcc)
                  (rest_g XF Hxs Hxr Hxp go pool bcc sb hd k st0 (Mem.nextblock m) Hgo Hp Hbcc Hsb Hpg Hbp Hk Hst0)
                  (NativeDone.done_keep lp H12 bm bc oc0 SafeB go pool (k * OW.OSZ) bcc Hbcc Hp Hpg Hbg st0 (Mem.nextblock m)
                     (XF hd pool k) Hsq Hbm_sym Hbc_sym Hoc0 Hgo (xf_bm XF Hxs pool hd k Hp)
                     (BhvStep.native_res_on_split lp pool (k * OW.OSZ) bcc _ _ NativeSweep.bulk_sites NativeSweep.idle_sites (NativeSweep.spawn_sites ++ NativeSweep.own_sites ++ NativeSweep.own2_sites ++ NativeSweep.obj_sites)
                       bulk_split (NativeBulk.bulk_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv go pool bcc k Hgo Hp Hbcc Hk
                        st0 (Mem.nextblock m) (XF hd pool k) Hst0
                        (fun g la rs HXg Sl R => conj (Hxr pool hd k g Hp Hk HXg la rs Sl R)
                           (fun Pf => Hxt Pf pool hd k g Hp Hk HXg la rs Sl R))
                        (fun g g1 HPg HPg1 => Hxs pool hd k g g1 Hp HPg HPg1))
                       (BhvStep.native_res_on_split lp pool (k * OW.OSZ) bcc _ _ (NativeSweep.spawn_sites ++ NativeSweep.own_sites ++ NativeSweep.own2_sites ++ NativeSweep.obj_sites) NativeSweep.spawn_sites (NativeSweep.own_sites ++ NativeSweep.own2_sites ++ NativeSweep.obj_sites) run_split
                       (NativeRunTab.run_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 HSafeB_scr HSafeB_gs HSafeB_gsv go pool bcc k Hgo Hp Hbcc Hk
                        st0 (Mem.nextblock m) (XF hd pool k) (ex_intro _ st0 (conj eq_refl Hst0)) (Hxp pool hd k Hp Hk)
                        (fun g la rs HXg Sl R => conj (Hxr pool hd k g Hp Hk HXg la rs Sl R)
                           (fun Pf => Hxt Pf pool hd k g Hp Hk HXg la rs Sl R))
                        (fun g g1 HPg HPg1 => Hxs pool hd k g g1 Hp HPg HPg1) (Hxn pool hd k))
                       (BhvStep.native_res_on_split lp pool (k * OW.OSZ) bcc _ _ (NativeSweep.own_sites ++ NativeSweep.own2_sites ++ NativeSweep.obj_sites) NativeSweep.own_sites (NativeSweep.own2_sites ++ NativeSweep.obj_sites) own_split
                       (NativeOwn.own_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 HSafeB_scr HSafeB_gs HSafeB_gsv go pool bcc k Hgo Hp Hbcc Hk
                        st0 (Mem.nextblock m) (XF hd pool k) (ex_intro _ st0 (conj eq_refl Hst0)) (Hxp pool hd k Hp Hk)
                        (fun g la rs HXg Sl R => conj (Hxr pool hd k g Hp Hk HXg la rs Sl R)
                           (fun Pf => Hxt Pf pool hd k g Hp Hk HXg la rs Sl R))
                        (fun g g1 HPg HPg1 => Hxs pool hd k g g1 Hp HPg HPg1) (Hxn pool hd k))
                       (BhvStep.native_res_on_split lp pool (k * OW.OSZ) bcc _ _ (NativeSweep.own2_sites ++ NativeSweep.obj_sites) NativeSweep.own2_sites NativeSweep.obj_sites own2_split
                       (NativeOwn2.own2_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 HSafeB_scr HSafeB_gs HSafeB_gsv go pool bcc k Hgo Hp Hbcc Hk
                        st0 (Mem.nextblock m) (XF hd pool k) (ex_intro _ st0 (conj eq_refl Hst0)) (Hxp pool hd k Hp Hk)
                        (fun g la rs HXg Sl R => conj (Hxr pool hd k g Hp Hk HXg la rs Sl R)
                           (fun Pf => Hxt Pf pool hd k g Hp Hk HXg la rs Sl R))
                        (fun g g1 HPg HPg1 => Hxs pool hd k g g1 Hp HPg HPg1) (Hxn pool hd k))
                       (NativeObj.obj_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsq HSafeB_scr HSafeB_gs HSafeB_gsv HSafeB_syms go pool bcc k Hgo Hp Hbcc Hk
                        st0 (Mem.nextblock m) (XF hd pool k) (ex_intro _ st0 (conj eq_refl Hst0)) (Hxp pool hd k Hp Hk)
                        (fun g la rs HXg Sl R => conj (Hxr pool hd k g Hp Hk HXg la rs Sl R)
                           (fun Pf => Hxt Pf pool hd k g Hp Hk HXg la rs Sl R))
                        (fun g g1 HPg HPg1 => Hxs pool hd k g g1 Hp HPg HPg1) (Hxn pool hd k)))))))) as KR.
    destruct (BhvStep.cou_real lp H12 go pool (k * OW.OSZ) Hgo Hoc Hpg bcc Hbcc Hbp Hbg Hps sb Hsb
                (fun E => Hsp (eq_sym E))
                (INV go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k))
                (INVX go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k))
                (INVO go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k)) (TurnTab.Qout (v_s st0))
                (TurnTab.Qout_closed (v_s st0))
                (ObjInv.inv_scr lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc Hbcc Hp Hps st0 (Mem.nextblock m) (XF hd pool k))
                (ObjInv.inv_cur lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k))
                (ObjInv.inv_frame lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc Hbcc Hp Hpg Hbg st0 (Mem.nextblock m) (XF hd pool k))
                (fun st l st' m0 h1 h2 => ObjInv.inv_succ lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k) st l st' m0 h1 (proj1 h2))
                (fun st w l st' m0 h1 h2 => ObjInv.invx_succ lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k) st w l st' m0 h1 (proj1 h2))
                (ObjInv.invx_cur lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k))
                (ObjInv.invx_frame lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc Hbcc Hp Hpg Hbg st0 (Mem.nextblock m) (XF hd pool k))
                Hsq Hp (NvTab.PVr lp)
                (INVE go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k))
                (ObjInv.inve_frame lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc Hpg Hbg st0 (Mem.nextblock m) (XF hd pool k))
                (ObjInv.inve_inv lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k))
                KR KPRE (fun b le0 m0 t0 le0' m0' out st h1 h2 h3 h4 => KPOST b le0 m0 t0 le0' m0' out st h1 h2 h3 (proj1 h4))
                (ObjInv.inv_free lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc Hgo Hp st0 (Mem.nextblock m) (XF hd pool k))
                m t m' vr st0 Hst0 (conj HQ0 Ntn) HV0 HI Hev) as (st' & Hst' & (HQ' & _) & HV' & HI' & Hx).
    (* the exit state follows a BREAK-type command: never in the pole window *)
    pose proof (ObjInv.ext_nW st' Hx) as Hnw.
    (* the slot's mesh at the exit: a box / lid slot is in ring 9 (sdyn <> 0), so
       CtrCall.call_ctr reads the whole call *)
    assert (HCo : OW.coll_set G pool m' k).
    { assert (X : forall s mesh, (s = OW.BOXS /\ mesh = OW.BOXM) \/ (s = OW.LIDS /\ mesh = OW.LIDM) -> OW.coll_set1 G pool m' k s mesh).
      { intros s mesh Hsm b o Hs L _.
        assert (R' : v_s st' = s).
        { apply (runs_Vo lp pool k m' st' s HV'). unfold OW.runs. rewrite ld32_load, L. unfold OW.sym_is. rewrite Hs. apply Pos.eqb_refl. }
        assert (R : OW.runs G pool m k s = true).
        { apply (runs_Vo lp pool k m st0 s HV0).
          refine (proj1 (ObjFamily.Qfam_id (v_s st0) st' s _ HQ') R'). destruct Hsm as [(-> & _) | (-> & _)]; [ left | right; left ]; reflexivity. }
        assert (E9 : i = 9%nat).
        { apply (proj1 (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C) i k Hk'). unfold OW.sdyn.
          destruct Hsm as [(-> & _) | (-> & _)]; rewrite R; [ discriminate | ].
          destruct (OW.runs G pool m k OW.BOXS); discriminate. }
        apply (proj2 (CtrCall.call_ctr lp H12 Hsq bm bc oc0 SafeB go pool k m t m' vr Hgo Hp Hk HP
                 (ex_intro _ la (ex_intro _ rs (ex_intro _ i (conj Sl (conj Hr (conj (or_introl E9) Hk')))))) Hc Hev) s mesh Hsm R). }
      split; apply X; [ left | right ]; split; reflexivity. }
    pose proof (ObjExit.inv_exit lp bm bc oc0 SafeB go pool bcc k st0 (Mem.nextblock m) (XF hd pool k) m' st'
                  Hbm_sym Hbc_sym Hp Hbcc HSafeB_scr Hst0 Hst' HQ' HI' Hnw HV' Hx HCo) as HP'.
    split; [ exact HP' | ].
    destruct (ObjInv.inv_out lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 (Mem.nextblock m) (XF hd pool k) st' m' Hnw HI')
      as (_ & g & sg & Hg & HVg & HXg & Esg & _ & _ & U & _).
    (* the ghost's start state: st0, or sL (re-anchored; same script) *)
    assert (HQg : ObjFamily.Qfam (v_s sg) st').
    { destruct Esg as [-> | (Ec & ->)]; [ exact HQ' | ]. rewrite Ec in HQ'. exact HQ'. }
    exact (Hxc pool bcc hd k sg st' g m' Hp Hbcc Hk HQg Hg HVg U HP' HV' HXg).
  Qed.

  (* ---- the loop's own stores ---- *)
  Lemma gco_step : forall go pool k m m1, Genv.find_symbol G BS._gCurrentObject = Some go ->
    Genv.find_symbol G OLP._gObjectPool = Some pool ->
    Mem.store Mint32 m go 0 (OW.slot_v pool k) = Some m1 -> Pobjl m ->
    Pobjl m1 /\ BhvStep.cur go pool (k * OW.OSZ) m1
    /\ forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m1 pool la = OW.rings m pool la.
  Proof.
    intros go pool k m m1 Hgo Hp S HP.
    split; [ exact (P_of_pc _ (UnloadRows.gco_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 go pool k m m1
                                 Hgo Hp S (pc_of_P _ HP))) | split ].
    - unfold BhvStep.cur. rewrite (Mem.load_store_same _ _ _ _ _ _ S). reflexivity.
    - intros la Sl. apply rings_link.
      + intros j _. rewrite !ld32_load.
        split; apply (Mem.load_store_other _ _ _ _ _ _ S); left; apply (SNE _ _ _ _ Hp Hgo); idne.
      + intros z. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). left.
        apply (SNE _ _ _ _ Sl Hgo); idne.
  Qed.

  Lemma gco_side : forall go pool m m1 v, Genv.find_symbol G BS._gCurrentObject = Some go ->
    Genv.find_symbol G OLP._gObjectPool = Some pool -> Mem.store Mint32 m go 0 v = Some m1 ->
    (forall j, OW.ld32 m1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 m pool (j * OW.OSZ + OW.O_CMD))
    /\ OW.tsa G m1 = OW.tsa G m.
  Proof.
    intros go pool m m1 v Hgo Hp S. split.
    - intros j. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). left.
      apply (SNE _ _ _ _ Hp Hgo); idne.
    - apply tsa_ld. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left.
      apply (SNE _ _ _ _ Sb Hgo); idne.
  Qed.

  Lemma flg_step : forall go pool k m m1 i, Genv.find_symbol G OLP._gObjectPool = Some pool ->
    pool <> go -> Mem.store Mint16signed m pool (k * OW.OSZ + 2) (Vint i) = Some m1 -> Pobjl m ->
    BhvStep.cur go pool (k * OW.OSZ) m ->
    Pobjl m1 /\ BhvStep.cur go pool (k * OW.OSZ) m1
    /\ forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m1 pool la = OW.rings m pool la.
  Proof.
    intros go pool k m m1 i Hp Hpg S HP Hc.
    assert (Hz : k * OW.OSZ + 2 <= k * OW.OSZ + 2 /\ k * OW.OSZ + 2 + size_chunk Mint16signed <= k * OW.OSZ + 4)
      by (cbn [size_chunk]; lia).
    split; [ exact (P_of_pc _ (ObjGfl.gfl_pc lp bm Hbm_sym bc oc0 SafeB Hbc_sym pool k Hp m m1 Mint16signed _ i
                                 (pc_of_P _ HP) Hz S)) | split ].
    - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Hc | left; exact (fun E => Hpg (eq_sym E)) ].
    - intros la Sl. apply (ObjGfl.gfl_rings pool k m m1 Mint16signed _ i Hz S la).
      apply (SNE _ _ _ _ Sl Hp); idne.
  Qed.

  Lemma flg_side : forall pool k m m1 i, Genv.find_symbol G OLP._gObjectPool = Some pool ->
    Mem.store Mint16signed m pool (k * OW.OSZ + 2) (Vint i) = Some m1 ->
    (forall j, OW.ld32 m1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 m pool (j * OW.OSZ + OW.O_CMD))
    /\ OW.tsa G m1 = OW.tsa G m.
  Proof.
    intros pool k m m1 i Hp S. split.
    - intros j. rewrite !ld32_load. apply (Mem.load_store_other _ _ _ _ _ _ S). right.
      unfold OW.OSZ, OW.O_CMD. cbn [size_chunk]. lia.
    - apply tsa_ld. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left.
      apply (SNE _ _ _ _ Sb Hp); idne.
  Qed.

  Lemma ring_slot : forall ls m hd v, ObjLoop.in_ring_l G bm ls m hd v ->
    exists pool k, Genv.find_symbol G OLP._gObjectPool = Some pool /\ 0 <= k < OW.NSLOT /\ v = OW.slot_v pool k.
  Proof.
    intros ls m hd v ((pool & la & rs & i & k & (Sp & Sl & (fl & gol & gmo & sdp & gdi & fs & S3 & S4 & S5 & S6 & S7 & C))
                       & Hi & _ & Hk & Ev) & _).
    exists pool, k. split; [ exact Sp | split; [ | exact Ev ] ].
    exact (ObjLoop.ring_k m pool la rs i k (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) Hi Hk).
  Qed.

  (* the flag store and the call, from gCurrentObject = slot k *)
  Lemma upd_step_g : forall XF XO, xf_cou XF XO -> xf_st XF -> xf_ring XF -> xf_ter XF -> xf_mix XF -> xf_spawn XF -> xf_nr9 XF -> cou_keeps_g XF ->
    forall ls go pool hd k ta tb tc le m t1 le1 m1 t2 le2 m2 out,
    Genv.find_symbol G BS._gCurrentObject = Some go -> Genv.find_symbol G OLP._gObjectPool = Some pool ->
    0 <= k < OW.NSLOT -> tc <> ta ->
    Pobjl m -> XR ls hd pool k m -> nt_at pool k m -> XF hd pool k m -> BhvStep.cur go pool (k * OW.OSZ) m ->
    exec_stmt function_entry2 G empty_env le m (FLG ta tb tc (OR5 tc)) t1 le1 m1 Out_normal ->
    exec_stmt function_entry2 G empty_env le1 m1 CALL t2 le2 m2 out ->
    Pobjl m2 /\ XO hd pool k m2 /\ out = Out_normal.
  Proof.
    intros XF XO Hxc Hxs Hxr Hxt Hxm Hxp Hxn K ls go pool hd k ta tb tc le m t1 le1 m1 t2 le2 m2 out Hgo Hp Hk Hne HP HX Hnt HF Hc X1 X2.
    assert (Hpg : pool <> go) by (apply (SNE _ _ _ _ Hp Hgo); idne).
    assert (Hoc : 0 <= k * OW.OSZ <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    destruct (x_flg go pool _ ta tb tc (OR5 tc) le m t1 le1 m1 _ Hgo Hoc Hpg Hne eq_refl Hc X1) as (i & S & _).
    destruct (flg_step go pool k m m1 i Hp Hpg S HP Hc) as (HP1 & Hc1 & R1).
    destruct (flg_side pool k m m1 i Hp S) as (C1 & T1).
    pose proof (StepFree.sfr_store lp bm m m1 _ _ pool _ _ (proj1 (proj2 HP)) Hp eq_refl S) as F1.
    destruct (x_call _ _ _ _ _ _ X2) as ((vr & Hev) & ->).
    destruct (cou_step_g XF XO Hxc Hxs Hxr Hxt Hxm Hxp Hxn K ls go pool hd k m1 t2 m2 vr Hgo Hp Hk HP1 (xr_tr ls hd pool k m m1 HX HP1 R1 Hp) (nt_at_ld pool k m m1 C1 Hnt)
                (Hxs pool hd k m m1 Hp HP HP1 R1 C1 T1 F1 HF) Hc1 Hev) as (HP' & HF').
    exact (conj HP' (conj HF' eq_refl)).
  Qed.

  (* ---- THE REST ROWS, for any carried ghost fact ---- *)
  Theorem rest_saX : forall XF XO, xf_cou XF XO -> xf_st XF -> xf_ring XF -> xf_ter XF -> xf_mix XF -> xf_spawn XF -> xf_nr9 XF -> cou_keeps_g XF ->
    forall ls hd pool k le m t le' m' out,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT ->
    Pobjl m -> XR ls hd pool k m -> nt_at pool k m -> XF hd pool k m -> le ! OLP._firstObj = Some (OW.slot_v pool k) ->
    exec_stmt function_entry2 G empty_env le m
      (ObjLoop.app_seq (ObjLoop.loop_pre OLP.f_update_objects_starting_at) Sskip) t le' m' out ->
    Pobjl m' /\ XO hd pool k m'.
  Proof.
    intros XF XO Hxc Hxs Hxr Hxt Hxm Hxp Hxn K ls hd pool k le m t le' m' out Hp Hk HP Hin Hnt HF Hv Hx.
    rewrite sa_shape in Hx.
    assert (Hpt : exists b o, OW.slot_v pool k = Vptr b o) by (eexists; eexists; reflexivity).
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
      [ | exfalso; destruct (x_gco _ _ _ _ _ _ _ Hv Hpt X1) as (_ & _ & _ & _ & E); exact (Xn E) ].
    destruct (x_gco _ _ _ _ _ _ _ Hv Hpt X1) as (go & Hgo & S1 & -> & _).
    destruct (gco_step go pool k m m1 Hgo Hp S1 HP) as (HP1 & Hc1 & R1).
    destruct (gco_side go pool m m1 _ Hgo Hp S1) as (C1 & T1).
    pose proof (StepFree.sfr_store lp bm m m1 _ _ go _ _ (proj1 (proj2 HP)) Hgo eq_refl S1) as F1.
    pose proof (xr_tr ls hd pool k m m1 Hin HP1 R1 Hp) as HX1.
    pose proof (Hxs pool hd k m m1 Hp HP HP1 R1 C1 T1 F1 HF) as HF1.
    assert (Hpg : pool <> go) by (apply (SNE _ _ _ _ Hp Hgo); idne).
    assert (Hoc : 0 <= k * OW.OSZ <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    assert (Hne : OLP._t'3 <> OLP._t'1) by idne.
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)];
      [ | exfalso; destruct (x_flg go pool _ _ _ _ (OR5 OLP._t'3) _ _ _ _ _ _ Hgo Hoc Hpg Hne eq_refl Hc1 X3) as (_ & _ & E);
          exact (Xn E) ].
    apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)];
      [ | exfalso; destruct (x_call _ _ _ _ _ _ X5) as (_ & E); exact (Xn E) ].
    inv X6.
    destruct (upd_step_g XF XO Hxc Hxs Hxr Hxt Hxm Hxp Hxn K ls go pool hd k _ _ _ _ _ _ _ _ _ _ _ _ Hgo Hp Hk Hne HP1 HX1 (nt_at_ld pool k m m1 C1 Hnt) HF1 Hc1 X3 X5)
      as (HP' & HF' & _).
    exact (conj HP' HF').
  Qed.

  Theorem rest_tsX : forall XF XO, xf_cou XF XO -> xf_st XF -> xf_ring XF -> xf_ter XF -> xf_mix XF -> xf_spawn XF -> xf_nr9 XF -> cou_keeps_g XF ->
    (forall hd pool k m, XF hd pool k m -> XO hd pool k m) ->
    forall ls hd pool k le m t le' m' out,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT ->
    Pobjl m -> XR ls hd pool k m -> nt_at pool k m -> XF hd pool k m -> le ! OLP._firstObj = Some (OW.slot_v pool k) ->
    exec_stmt function_entry2 G empty_env le m
      (ObjLoop.app_seq (ObjLoop.loop_pre OLP.f_update_objects_during_time_stop) Sskip) t le' m' out ->
    Pobjl m' /\ XO hd pool k m'.
  Proof.
    intros XF XO Hxc Hxs Hxr Hxt Hxm Hxp Hxn K Kw ls hd pool k le m t le' m' out Hp Hk HP Hin Hnt HF Hv Hx.
    change (ObjLoop.loop_pre OLP.f_update_objects_during_time_stop) with TSL in Hx.
    rewrite ts_shape in Hx. destruct ts_pure as (P1 & P2).
    assert (Hpt : exists b o, OW.slot_v pool k = Vptr b o) by (eexists; eexists; reflexivity).
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
      [ | exfalso; destruct (x_gco _ _ _ _ _ _ _ Hv Hpt X1) as (_ & _ & _ & _ & E); exact (Xn E) ].
    destruct (x_gco _ _ _ _ _ _ _ Hv Hpt X1) as (go & Hgo & S1 & -> & _).
    destruct (gco_step go pool k m m1 Hgo Hp S1 HP) as (HP1 & Hc1 & R1).
    destruct (gco_side go pool m m1 _ Hgo Hp S1) as (C1 & T1).
    pose proof (StepFree.sfr_store lp bm m m1 _ _ go _ _ (proj1 (proj2 HP)) Hgo eq_refl S1) as F1.
    pose proof (xr_tr ls hd pool k m m1 Hin HP1 R1 Hp) as HX1.
    pose proof (Hxs pool hd k m m1 Hp HP HP1 R1 C1 T1 F1 HF) as HF1.
    assert (Hpg : pool <> go) by (apply (SNE _ _ _ _ Hp Hgo); idne).
    assert (Hoc : 0 <= k * OW.OSZ <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    assert (Hne8 : OLP._t'8 <> OLP._t'6) by idne.
    assert (Hne5 : OLP._t'5 <> OLP._t'3) by idne.
    (* the pure prefix *)
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)];
      [ | exfalso; exact (Xn (proj2 (pure_exec _ _ _ _ _ _ _ _ _ P1 X3))) ].
    destruct (pure_exec _ _ _ _ _ _ _ _ _ P1 X3) as (-> & _).
    apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)];
      [ | exfalso; exact (Xn (proj2 (pure_exec _ _ _ _ _ _ _ _ _ P2 X5))) ].
    destruct (pure_exec _ _ _ _ _ _ _ _ _ P2 X5) as (-> & _).
    (* the branch, then the trailing skip *)
    apply RA.seq_inv in X6 as [(t7 & le7 & m7 & t8 & X7 & X8) | (X7 & Xn)].
    2: { exfalso. inv X7.
         match goal with H : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => rename H into XX; destruct b end.
         - apply RA.seq_inv in XX as [(ta & lea & ma & tb & XA & XB) | (XA & Xn')].
           + destruct (x_call _ _ _ _ _ _ XB) as (_ & E). exact (Xn E).
           + destruct (x_flg go pool _ _ _ _ (OR5 OLP._t'8) _ _ _ _ _ _ Hgo Hoc Hpg Hne8 eq_refl Hc1 XA) as (_ & _ & E).
             exact (Xn' E).
         - destruct (x_flg go pool _ _ _ _ (AND5 OLP._t'5) _ _ _ _ _ _ Hgo Hoc Hpg Hne5 eq_refl Hc1 XX) as (_ & _ & E).
           exact (Xn E). }
    inv X8.
    inv X7.
    match goal with H : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => rename H into XX; destruct b end.
    - apply RA.seq_inv in XX as [(ta & lea & ma & tb & XA & XB) | (XA & Xn)].
      + destruct (upd_step_g XF XO Hxc Hxs Hxr Hxt Hxm Hxp Hxn K ls go pool hd k _ _ _ _ _ _ _ _ _ _ _ _ Hgo Hp Hk Hne8 HP1 HX1 (nt_at_ld pool k m m1 C1 Hnt) HF1 Hc1 XA XB)
          as (HP' & HF' & _).
        exact (conj HP' HF').
      + exfalso.
        destruct (x_flg go pool _ _ _ _ (OR5 OLP._t'8) _ _ _ _ _ _ Hgo Hoc Hpg Hne8 eq_refl Hc1 XA) as (_ & _ & E).
        exact (Xn E).
    - destruct (x_flg go pool _ _ _ _ (AND5 OLP._t'5) _ _ _ _ _ _ Hgo Hoc Hpg Hne5 eq_refl Hc1 XX) as (i & S & _).
      destruct (flg_step go pool k m1 _ i Hp Hpg S HP1 Hc1) as (HP2 & _ & R2).
      destruct (flg_side pool k m1 _ i Hp S) as (C2 & T2).
      pose proof (StepFree.sfr_store lp bm m1 _ _ _ pool _ _ (proj1 (proj2 HP1)) Hp eq_refl S) as F2.
      exact (conj HP2 (Kw _ _ _ _ (Hxs pool hd k m1 _ Hp HP1 HP2 R2 C2 T2 F2 HF1))).
  Qed.

  (* ---- THE STEP ROWS (all but the turn scripts), with nxq assumed
     at the step's start: the walk gives it from the lid clause ---- *)
  Lemma pobj_act : forall m, Pobjl m -> ActionValueFrame.action_sat Taint.not_tainted m bm.
  Proof.
    intros m (_ & Hphi & _) v L. destruct Hphi as ((Ha & _) & _).
    exact (NoAActions.R_noA_not_tainted _ (Ha v L)).
  Qed.

  Definition two (f : function) : Prop := f = OLP.f_update_objects_starting_at \/ f = OLP.f_update_objects_during_time_stop.

  (* the rows below are for a slot k that runs none of TurnTab.tn_list;
     TurnRow puts the turn scripts beside them (StepFree's shapes) *)
  Definition step_row_nt (Q : mem -> Prop) (ls : list nat) (f : function) : Prop :=
    forall hd pool k le m t le' m' out, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> nt_at pool k m ->
      Pobjl m -> Q m -> ObjLoop.in_ring_l G bm ls m hd (OW.slot_v pool k) -> le ! OLP._firstObj = Some (OW.slot_v pool k) ->
      exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out ->
      Pobjl m' /\ ObjLoop.in_ring_l G bm ls m' hd (OW.slot_v pool k).
  Definition ter_row_nt (Q : mem -> Prop) (f : function) : Prop :=
    forall hd pool k le m t le' m' out, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> nt_at pool k m ->
      Pobjl m -> Q m -> ObjLoop.in_ring_l G bm ObjLoop.ter_ls m hd (OW.slot_v pool k) -> le ! OLP._firstObj = Some (OW.slot_v pool k) ->
      exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out ->
      Pobjl m' /\ ObjLoop.in_ring_l G bm ObjLoop.ter_ls m' hd (OW.slot_v pool k) /\ ter_abd G m m'.

  Theorem step_f : forall ls f, two f -> (ClearKeep.pflag = true -> ls = ObjLoop.ter_ls) -> cou_keeps ls ->
    step_row_nt nxq ls f.
  Proof.
    intros ls f Tf T K hd pool k le m t le' m' out Hp Hk Hnt HP HN Hin Hv Hx.
    pose proof (row_g (XR ls) K) as K'.
    destruct Tf as [-> | ->].
    - exact (rest_saX (XN (XR ls)) (XR ls) (xn_cou _ _ (xr_cou ls)) (xn_st _ (xr_st ls)) (xn_ring _ (xr_ring ls)) (xn_ter _ (xr_ter ls T))
        (xn_mix _ (xr_mix ls)) (xn_spawn _ (xr_spawn ls)) (xn_nr9 _) K' ls hd pool k le m t le' m' out Hp Hk HP Hin Hnt (conj Hin HN) Hv Hx).
    - exact (rest_tsX (XN (XR ls)) (XR ls) (xn_cou _ _ (xr_cou ls)) (xn_st _ (xr_st ls)) (xn_ring _ (xr_ring ls)) (xn_ter _ (xr_ter ls T))
        (xn_mix _ (xr_mix ls)) (xn_spawn _ (xr_spawn ls)) (xn_nr9 _) K' (fun _ _ _ _ H => proj1 H) ls hd pool k le m t le' m' out Hp Hk HP Hin Hnt (conj Hin HN) Hv Hx).
  Qed.

  (* the terrain rows (XF := XT, from the step's start m): ter_post's (a),
     (b), (d) are carried by the ghost; (c), the counter, is ter_ctr_row *)
  Theorem ter_f : forall f, two f -> cou_keeps_t ObjLoop.ter_ls -> ter_row_nt nxq f.
  Proof.
    intros f Tf K hd pool k le m t le' m' out Hp Hk Hnt HP HN Hin Hv Hx.
    pose (XT0 := XT ObjLoop.ter_ls m). pose proof (row_g XT0 (K m)) as K'.
    assert (T : ClearKeep.pflag = true -> ObjLoop.ter_ls = ObjLoop.ter_ls) by reflexivity.
    assert (H : Pobjl m' /\ XT0 hd pool k m').
    { destruct Tf as [-> | ->].
      - exact (rest_saX (XN XT0) XT0 (xn_cou _ _ (xt_cou _ m)) (xn_st _ (xt_st _ m)) (xn_ring _ (xt_ring _ m)) (xn_ter _ (xt_ter _ m T))
          (xn_mix _ (xt_mix _ m)) (xn_spawn _ (xt_spawn _ m)) (xn_nr9 _) K' ObjLoop.ter_ls hd pool k le m t le' m' out Hp Hk HP Hin Hnt
          (conj (conj Hin (ter_abd_refl G m)) HN) Hv Hx).
      - exact (rest_tsX (XN XT0) XT0 (xn_cou _ _ (xt_cou _ m)) (xn_st _ (xt_st _ m)) (xn_ring _ (xt_ring _ m)) (xn_ter _ (xt_ter _ m T))
          (xn_mix _ (xt_mix _ m)) (xn_spawn _ (xt_spawn _ m)) (xn_nr9 _) K' (fun _ _ _ _ H => proj1 H) ObjLoop.ter_ls hd pool k le m t le' m' out Hp Hk HP Hin Hnt
          (conj (conj Hin (ter_abd_refl G m)) HN) Hv Hx). }
    destruct H as (HP' & HX' & A).
    exact (conj HP' (conj HX' A)).
  Qed.
End STEP.

(* the two facts of the two stages: StepFree.Qt with the flag on (terrain),
   nr9 alone with it off *)
Lemma nxq_on : forall lp m, StepFree.Qt (lp_ge lp) m -> @nxq lp ClearKeep.pf_on m.
Proof. intros lp m (H1 & H2). exact (conj H1 (fun _ => H2)). Qed.
Lemma nxq_off : forall lp m, StepFree.nr9 (lp_ge lp) m -> @nxq lp ClearKeep.pf_off m.
Proof. intros lp m H. split; [ exact H | intros E; discriminate E ]. Qed.

(* ---------------------------------------------------------------------- *)
(* 5. The scripts are SafeB: SafeB_syms_ok (d) names behavior_data's       *)
(*    globals, and every script of the VM table is one (vm).               *)
(* ---------------------------------------------------------------------- *)
Lemma fb_mem : forall (P : ident -> bool) (l : list ident), forallb P l = true ->
  forall s, In s l -> P s = true.
Proof. intros P l H s Hs. exact (proj1 (forallb_forall P l) H s Hs). Qed.

Lemma scr_bd_b : forallb (fun s => CensusV2.mem_id s SpawnInit.bhv_data_syms) (map v_s vm_tab) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem scr_safe : forall lp (SafeB : block -> Prop),
  (forall id b, CensusV2.mem_id id SpawnInit.bhv_data_syms = true ->
     Genv.find_symbol (lp_ge lp) id = Some b -> SafeB b) ->
  forall b, BhvStep.scr_b lp b -> SafeB b.
Proof.
  intros lp SafeB H b (s & Hs & Hf).
  exact (H s b (fb_mem (fun s => CensusV2.mem_id s SpawnInit.bhv_data_syms) (map v_s vm_tab) scr_bd_b s Hs) Hf).
Qed.
