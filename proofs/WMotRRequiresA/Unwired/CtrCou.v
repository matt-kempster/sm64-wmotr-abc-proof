(* ===================================================================== *)
(* CtrCou (GOAL 2, toward ObjStep.ter_ctr_row; Unwired): cur_obj_update's  *)
(* code around the script loop leaves the counter alone.                    *)
(*   pre_ok     COU_PRE (the distance / angle to Mario, the timer reset):   *)
(*              LinkWalk's walk, so LInv and LRel                           *)
(*   post_quiet COU_POST, from any temps: only gCurrentObject = the slot is *)
(*              asked; no global but the two room counters changes          *)
(*              (TailRun's pieces), so gSurfacesAllocated does not          *)
(*   ter_words  the script commands the three terrain scripts reach         *)
(*                                                                         *)
(* PLAN for ter_ctr_row (not written yet).  Section BhvStep.dloop asks only *)
(* cmd_row_op for each opcode and Hinv; use it with Qs = "in ter_states".   *)
(*  INV st m: LInv; scr_ok, cmdtab_ok, both mesh_ok; tsa as at the start;   *)
(*   word 0: begin_ok's facts; box / lid at word 4 on: collisionData = the  *)
(*   mesh; and EITHER the counter is the start's (box / lid: Kc and the     *)
(*   type halfword) OR st is END_LOOP and the counter is within dyn.        *)
(*  INVx (after END_LOOP): LInv and the counter within dyn.                 *)
(*  Rows 0 8 9 14 17 42 45: BhvStep's hd_* lemmas, not its row_* (those ask *)
(*   Hinv_succ, false at LOAD_COLLISION_DATA); LinkWalk.dvm_inv takes LInv  *)
(*   across PfrN and the field stores (ter_fields).  Row 12:                *)
(*   row_call_native with native_keep from CtrBox.box_loop_ctr (Links, NR), *)
(*   CtrLid (after the load: CtrBox.X3_links, X3_nr), LinkBox.ter_nat_ok    *)
(*   and coinf_loop_ok; the V half is NR on RSL's [460, 500).               *)
(*  Around: BhvStep.copyin, copyout, pre_ok, post_quiet (EnvSwap for the    *)
(*   filler), ObjStep.x_gco, x_flg, x_call, gco_step.                       *)
(* HYPOTHESES and their clauses:                                            *)
(*   obj_w / lvl_w      linv_of, spool_ok, mesh_ok, scr_ok, cmdtab_ok       *)
(*   surf_obj_ok        the closed node set (CtrClosed.cl_of): NOT new      *)
(*   Pobjl              globals valid (ObjInv.sym_valid): NOT new           *)
(*   NEW node24         ObjWorld.obj_w; its keeps are every store at bytes  *)
(*                      0-1 of a slot                                       *)
(*   NEW coll_set       ObjWorld.ter_ok, beside coll_pin; LcdKeep           *)
(*   NEW pool block     spool_ok says P is above the globals, not that it   *)
(*       valid          is a valid block (Kc.k_vP)                          *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_script object_helpers math_util object_list_processor.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require BhvStep BhvVM TerCtrCensus ObjLoop PreKeep PostWalk TailRun TailPe ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import TabDef Unwired.LinkWalk.
From SM64.Proofs.WMotRRequiresA Require Unwired.LinkBox.
Import ListNotations.
Local Open Scope Z_scope.
Module BS := behavior_script.
Module OW := ObjWorld.
Module LB := LinkBox.
Module PR := PreKeep.
Module PO := PostWalk.
Module TR := TailRun.
Notation CEBS := (prog_comp_env BS.prog).

(* ---------------------------------------------------------------------- *)
(* 1. The script words.                                                     *)
(* ---------------------------------------------------------------------- *)
(* (word index, opcode, byte2: the field of a rawData store) *)
Definition ter_ws (s : ident) : list (nat * Z * Z) :=
  map (fun st => (BhvVM.v_i st, TerCtrCensus.op_of st, match BhvVM.word_at (BhvVM.v_s st) (BhvVM.v_i st) with Some w => BhvVM.byte2 w | None => -1 end))
    (filter (fun st => Pos.eqb (BhvVM.v_s st) s) TerCtrCensus.ter_states).
(* BEGIN 0, BEGIN_LOOP 8, END_LOOP 9, CALL_NATIVE 12, SET_FLOAT 14 (field 67),
   OR_INT 17 (field 1), LOAD_COLLISION_DATA 42, SET_HOME 45 (fields 55..57) *)
Lemma ter_words : ter_ws OW.LIDS = [(12%nat, 9, 0); (10%nat, 12, 0); (8%nat, 12, 0); (7%nat, 8, 0); (5%nat, 12, 0); (4%nat, 45, 0); (2%nat, 42, 0); (1%nat, 17, 1); (0%nat, 0, 9)]
  /\ ter_ws OW.COINF = [(7%nat, 9, 0); (5%nat, 12, 0); (4%nat, 8, 0); (2%nat, 12, 0); (1%nat, 17, 1); (0%nat, 0, 11)]
  /\ ter_ws OW.BOXS = [(10%nat, 9, 0); (8%nat, 12, 0); (7%nat, 8, 0); (6%nat, 45, 0); (5%nat, 14, 67); (4%nat, 17, 1); (2%nat, 42, 0); (1%nat, 17, 1); (0%nat, 0, 9)].
Proof. split; [ | split ]; vm_compute; reflexivity. Qed.
(* the rawData cells they store miss LinkWalk.XL *)
Lemma ter_fields : forallb (fun f => negb (hits XL (136 + 4 * f) 4)) [1; 55; 56; 57; 67] = true.
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 2. COU_PRE.                                                              *)
(* ---------------------------------------------------------------------- *)
Definition ptab : list (ident * nat * list ak) := [
  (math_util._atan2_lookup, 13, [any; any]); (math_util._atan2s, 13, [any; any]);
  (object_helpers._dist_between_objects, 21, [any; any]); (object_helpers._obj_angle_to_object, 21, [any; any])]%nat.
Definition ptab_of : atab := map (fun c => let '(g, _, ks) := c in (g, ks)) ptab ++ ltab_of.
Lemma ptab_ok : forallb (l_ent_ok ptab_of) ptab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ptab_rft : forallb (fun c => negb (mem_i (fst (fst c)) lrft)) ptab = true.
Proof. vm_compute. reflexivity. Qed.
Definition PSS : list ident := fst (sets_of XA4 [] BS.f_cur_obj_update).
Lemma pre_chk : l_chk bset CEBS ptab_of lrft PSS [] ([], []) [] [] [BS._filler] false (ObjLoop.app_seq BhvStep.COU_PRE Sskip) = true.
Proof. vm_compute. reflexivity. Qed.

Section COU.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Notation INV := (LInv lp pool gB la fl gol k0 nb0).
  Notation REL := (LRel lp pool k0 nb0).

  Theorem pre_ok : forall bF m t le' m' out, INV m -> Ple nb0 bF ->
    exec_stmt function_entry2 G (BhvStep.cou_env bF) (create_undef_temps (fn_temps BS.f_cur_obj_update)) m
      (ObjLoop.app_seq BhvStep.COU_PRE Sskip) t le' m' out -> INV m' /\ REL m m'.
  Proof.
    intros bF m t le' m' out HI HF Hx.
    refine (match l_stmt_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 ptab_of lrft _ _ _ _ _ _ _ _ _ Hx CEBS PSS [] ([], []) [] [] [BS._filler] false _ pre_chk _ _ HI
            with conj A (conj B _) => conj A B end).
    - intros f ks H b fd Hs Hff. destruct (a_find_split ptab ltab_of f ks H) as [(i & Hin) | Hl'].
      + pose proof (proj1 (forallb_forall _ _) ptab_ok _ Hin) as Hc. pose proof (proj1 (forallb_forall _ _) ptab_rft _ Hin) as Hr.
        cbn [fst] in Hr. apply negb_true_iff in Hr. unfold l_ent_ok, s_body in Hc.
        destruct (nth_error lprogs i) as [p|] eqn:Hn; [ | discriminate Hc ].
        destruct ((prog_defmap p) ! f) as [[[fn|ef]|v]|] eqn:Edm; try discriminate Hc.
        left. exists fn, (prog_comp_env p). split; [ | split; [ | exact Hc ] ].
        * exact (SpawnNv.pin lp _ _ _ _ _ (oLO lp H12 i p Hn) Edm Hs Hff).
        * intros id co Hco. exact (linkorder_comp_env_extends lp p id co (oLO lp H12 i p Hn) Hco).
      + right. exact (LB.l_tab_sem lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 f ks Hl' b fd Hs Hff).
    - exact (BhvStep.bs_cenv lp H12).
    - generalize PSS (fn_temps BS.f_cur_obj_update). intros ss ts. exact (LB.tm_undef lp pool gB k0 nb0 ts ss []).
    - split.
      + intros x b ty Hx0. unfold BhvStep.cou_env in Hx0. rewrite PTree.gsspec in Hx0.
        destruct (peq x BS._filler) as [->|]; [ | rewrite PTree.gempty in Hx0; discriminate Hx0 ]. injection Hx0 as <- <-.
        split; [ intros ->; exact (Plt_strict _ (Plt_Ple_trans _ _ _ (g_lt lp nb0 Hnb0 _ _ Hp) HF)) | ].
        split; [ | reflexivity ].
        intros [E | (_ & Q & _)]; [ | exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q HF)) ].
        subst bF. exact (Plt_strict _ (Plt_Ple_trans _ _ _ (g_lt lp nb0 Hnb0 _ _ HgB) HF)).
      + intros x Hx0. apply mem_i_true in Hx0. destruct Hx0 as [<- | []]. unfold BhvStep.cou_env. rewrite PTree.gss. discriminate.
  Qed.

  (* ---- 3. COU_POST ---- *)
  Variable bcc : block.
  Hypothesis Hbc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Lemma npg : pool <> gB. Proof. exact (ne_g lp _ _ _ _ Hp HgB eq_refl). Qed.
  Lemma nbp : bcc <> pool. Proof. exact (ne_g lp _ _ _ _ Hbc Hp eq_refl). Qed.
  Notation OFF := (Mem.unchanged_on (fun b _ => b <> pool)).
  Lemma off_un : forall H m m1, TR.UN pool (k0 * OW.OSZ) H m m1 -> OFF m m1.
  Proof. intros H m m1 U. refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z N _ (E & _). exact (N E). Qed.

  Definition CK : True := I.
  Print CK.
  Theorem post_quiet : forall le m t le' m' out, Mem.load Mint32 m gB 0 = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))) -> Mem.valid_block m pool ->
    exec_stmt function_entry2 G empty_env le m BhvStep.COU_POST t le' m' out ->
    forall ch g b z, Genv.find_symbol G g = Some b -> Mem.valid_block m b -> mem_i g (POOL :: PO.CTRS) = false ->
      Mem.load ch m' b z = Mem.load ch m b z.
  Proof.
    intros le m t le' m' out HC HV H. assert (HR : PO.R0 gB pool k0 m) by exact (conj HC HV).
    rewrite PO.post_shape in H.
    apply PR.sq in H as (? & ? & m1 & ? & X1 & H); [ | reflexivity ].
    apply (PO.tim_step lp H12 Hsq gB pool bcc k0 HgB Hk0 npg nbp) in X1 as ((C1 & R1) & _); [ | exact HR ].
    apply PR.sq in H as (? & ? & mA & ? & X1 & H); [ | reflexivity ].
    apply (PO.act_step lp H12 Hsq gB pool bcc k0 HgB Hk0 npg nbp) in X1 as ((C2 & R2) & _); [ | exact R1 ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    eapply TR.setf_step in X1; [ | first [ eassumption | exact npg | exact nbp ] .. ]. destruct X1 as (-> & f & Lf & Of).
    apply (PO.sqs_split lp _ _ _ _ _ _ _ _ PO.mids_plain) in H as (? & ? & mB & ? & X1 & H).
    change (PO.sqs PO.MIDs Sskip) with PO.MID in X1.
    eapply TR.mid_frame in X1; [ | first [ eassumption | exact npg | exact nbp | exact PO.mid_any | intros k b E; discriminate E ] .. ].
    destruct X1 as (UB & R3).
    apply (PO.last_step lp H12 Hsq gB pool bcc k0 HgB Hk0 npg nbp Hp) in H as (mC & (CC & _ & _) & Ct); [ | exact R3 ].
    assert (U : OFF m mC).
    { eapply Mem.unchanged_on_trans; [ exact (off_un _ _ _ (proj1 C1)) | ]. eapply Mem.unchanged_on_trans; [ exact (off_un _ _ _ (proj1 C2)) | ].
      eapply Mem.unchanged_on_trans; [ exact (off_un _ _ _ UB) | exact (off_un _ _ _ (proj1 CC)) ]. }
    intros ch g b z Sg V E. cbn [mem_i existsb] in E. apply orb_false_iff in E as [E1 E].
    transitivity (Mem.load ch mC b z).
    - destruct Ct as [-> | (id & b1 & i & Hid & S1 & St)]; [ reflexivity | ].
      apply (Mem.load_store_other _ _ _ _ _ _ St). left. intros ->.
      assert (Q : id = g) by (eapply Genv.genv_vars_inj; eassumption). subst id. exact (mem_i_false _ _ E Hid).
    - apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i _. exact (ne_g lp _ _ _ _ Sg Hp E1).
  Qed.
End COU.
