(* ======================================================================= *)
(* CanKeep.v -- bhvCannon@12, bhv_cannon_base_loop (GOAL 2 objects).         *)
(*   poke      a ghost's cell rewritten (no write permission asked)          *)
(*   loop_vals the native is one action, then stores of no pointer           *)
(*   can_keep  native_res_on at bhvCannon@12                                 *)
(* The exit ghost gn is the entry ghost with the native's changes; GPN's     *)
(* frame-boundary ghost is gn with oPrevAction and oTimer stepped.           *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data spawn_sound audio_external area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs Require SpawnBodies FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require FfWorld ObjWorld ObjAlloc ClearKeep BhvStep ObjFamily ObjSelf NvTab NativeVals SpawnNv
  ObjInv ObjRows ObjExit SpawnPc StepFree PostKeep PreKeep NativeSweep TurnTab TabDef LidReal LsContract SndXc FrFoot.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead LidHold LidStep.
From SM64.Proofs.WMotRRequiresA.Unwired Require CanMove.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CanRun CanCall.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module BA := SM64.Generated.behavior_actions.
Definition none : block -> Prop := fun _ => False.

(* ---- 1. a cell rewritten ---- *)
Section POKE.
  Variables (m : mem) (b : block) (z : Z) (v : val).
  Definition poke : mem.
  Proof.
    refine (Mem.mkmem (PMap.set b (Mem.setN (encode_val Mint32 v) z ((Mem.mem_contents m) !! b)) (Mem.mem_contents m))
              (Mem.mem_access m) (Mem.nextblock m) (Mem.access_max m) (Mem.nextblock_noaccess m) _).
    intros b'. rewrite PMap.gsspec. destruct (peq b' b); [ rewrite Mem.setN_default | ]; apply Mem.contents_default.
  Defined.
  Lemma poke_out : forall b' o, ~ (b' = b /\ z <= o < z + 4) ->
    ZMap.get o ((Mem.mem_contents poke) !! b') = ZMap.get o ((Mem.mem_contents m) !! b').
  Proof.
    intros b' o H. unfold poke. cbn [Mem.mem_contents]. rewrite PMap.gsspec. destruct (peq b' b) as [-> | N]; [ | reflexivity ].
    apply Mem.setN_other. intros r Hr. rewrite encode_val_length in Hr. cbn in Hr. intros ->. apply H. split; [ reflexivity | lia ].
  Qed.
  Lemma poke_in : forall o, z <= o < z + 4 -> In (ZMap.get o ((Mem.mem_contents poke) !! b)) (encode_val Mint32 v).
  Proof.
    intros o H. unfold poke. cbn [Mem.mem_contents]. rewrite PMap.gss. apply Mem.setN_in. rewrite encode_val_length. cbn. lia.
  Qed.
  Lemma poke_un : Mem.unchanged_on (fun b' o => ~ (b' = b /\ z <= o < z + 4)) m poke.
  Proof. constructor; [ apply Ple_refl | intros; reflexivity | intros b' o H _; exact (poke_out b' o H) ]. Qed.
  Lemma poke_ld : forall w, Mem.load Mint32 m b z = Some w -> Mem.load Mint32 poke b z = Some (Val.load_result Mint32 v).
  Proof.
    intros w L. pose proof (Mem.load_valid_access _ _ _ _ _ L) as VA.
    destruct (Mem.valid_access_load poke Mint32 b z VA) as (w' & L'). rewrite L'. f_equal.
    rewrite (Mem.load_result _ _ _ _ _ L'). unfold poke. cbn [Mem.mem_contents]. rewrite PMap.gss.
    change (size_chunk_nat Mint32) with (List.length (encode_val Mint32 v)) || rewrite <- (encode_val_length Mint32 v).
    rewrite Mem.getN_setN_same. apply decode_encode_val_general || exact (decode_encode_val_similar v Mint32 Mint32 _ eq_refl eq_refl (decode_encode_val_general v Mint32 Mint32)).
  Qed.
  Lemma poke_nv : forall w, v = Vint w -> BhvStep.nvB none m poke.
  Proof.
    intros w Ev. split; [ intros b' o k p _; exact (iff_refl _) | ]. intros b' o _ _ Hne.
    destruct (peq b' b) as [E | N]; [ | exfalso; apply Hne, poke_out; intros (E & _); exact (N E) ].
    destruct (zle z o) as [A | A]; [ destruct (zlt o (z + 4)) as [B | B] | ]; [ | exfalso; apply Hne, poke_out; lia .. ].
    subst b'. apply (BhvStep.encode_cvok none Mint32 v); [ | exact (poke_in o (conj A B)) ]. rewrite Ev. exact I.
  Qed.
End POKE.

(* an int cell's bytes hold no pointer *)
Lemma vint_frag : forall m b z w o, Mem.load Mint32 m b z = Some (Vint w) -> z <= o < z + 4 ->
  BhvStep.pmvok none (ZMap.get o ((Mem.mem_contents m) !! b)).
Proof.
  intros m b z w o L H. pose proof (Mem.load_result _ _ _ _ _ L) as E.
  change (size_chunk_nat Mint32) with 4%nat in E. cbn [Mem.getN] in E.
  assert (C : o = z \/ o = z + 1 \/ o = z + 1 + 1 \/ o = z + 1 + 1 + 1) by lia.
  set (c := (Mem.mem_contents m) !! b) in *. clearbody c.
  assert (K : forall a1 a2 a3 a4, Vint w = decode_val Mint32 [a1; a2; a3; a4] ->
            BhvStep.pmvok none a1 /\ BhvStep.pmvok none a2 /\ BhvStep.pmvok none a3 /\ BhvStep.pmvok none a4).
  { clear. intros a1 a2 a3 a4 E. unfold decode_val in E. destruct (proj_bytes [a1; a2; a3; a4]) as [l |] eqn:P.
    - cbn in P. destruct a1; try discriminate P. destruct a2; try discriminate P. destruct a3; try discriminate P. destruct a4; try discriminate P.
      repeat split.
    - clear P. change Archi.ptr64 with false in E. cbv iota in E. unfold proj_value in E.
      destruct a1 as [ | | v q n ]; try discriminate E.
      destruct (check_value (size_quantity_nat Q32) v Q32 [Fragment v q n; a2; a3; a4]) eqn:CV; [ | discriminate E ].
      assert (Ev : v = Vint w) by (destruct v; cbn in E; try discriminate E; injection E as <-; reflexivity). subst v.
      cbn [size_quantity_nat check_value] in CV.
      destruct a2 as [ | | v2 q2 n2 ]; [ rewrite ?andb_false_r in CV; discriminate CV .. | ].
      destruct a3 as [ | | v3 q3 n3 ]; [ rewrite ?andb_false_r in CV; discriminate CV .. | ].
      destruct a4 as [ | | v4 q4 n4 ]; [ rewrite ?andb_false_r in CV; discriminate CV .. | ].
      repeat (apply andb_prop in CV as [CV ?]). 
      repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end.
      repeat match goal with H : proj_sumbool (Val.eq _ _) = true |- _ => apply proj_sumbool_true in H end. subst.
      repeat split. }
  destruct (K _ _ _ _ E) as (K1 & K2 & K3 & K4). destruct C as [-> | [-> | [-> | ->]]]; assumption.
Qed.
Lemma poke_back : forall m b z v w, Mem.load Mint32 m b z = Some (Vint w) -> BhvStep.nvB none (poke m b z v) m.
Proof.
  intros m b z v w L. split; [ intros b' o k p _; exact (iff_refl _) | ]. intros b' o _ _ Hne.
  destruct (peq b' b) as [-> | N]; [ | exfalso; apply Hne; symmetry; apply poke_out; intros (E & _); exact (N E) ].
  destruct (zle z o) as [A | A]; [ destruct (zlt o (z + 4)) as [B | B] | ]; [ | exfalso; apply Hne; symmetry; apply poke_out; lia .. ].
  exact (vint_frag m b z w o L (conj A B)).
Qed.

(* ---- 2. the native: one action, then no pointer ---- *)
Section VALS.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco bt : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Sbt : Genv.find_symbol ge BA._sOpenedCannonActions = Some bt.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Hypothesis Fact : forall n f fn, nth_error can_acts n = Some f -> nth_error acts n = Some fn -> is_fn ge f fn.
Hypothesis Fcaf : is_fn ge BA._cur_obj_call_action_function OH.f_cur_obj_call_action_function.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Ltac fk := match goal with
  | |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <- end.
Ltac gc := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | fk ]; rewrite ?add_repr; cbn [Z.add]; evs).
Ltac wk := match goal with
  | |- forall v : val, sem_binary_operation _ One _ _ _ _ _ = Some v -> _ => intros ? _; evs; apply cond_any
  | |- forall v : val, sem_binary_operation _ Oadd ?a ?ta ?b ?tb ?m = Some v -> _ => let w := fresh "w" in let E := fresh "E" in intros w E;
      assert (BhvStep.pvok none w) by (let K := fresh "K" in pose proof (fun H => SpawnNv.add_ar_np _ _ _ _ _ _ _ _ (or_introl eq_refl) H E) as K; specialize (K eq_refl); destruct w; try exact I; destruct (K _ _ eq_refl)); clear E; destruct w; first [ contradiction | evs ]
  | |- _ = _ /\ _ => split; [ reflexivity | ]
  | |- bop _ _ Oadd _ _ ?v _ _ => is_var v; destruct v; evs
  | |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => let E := fresh "E" in intros ? E; cbn in E; discriminate E
  | |- if ?b then _ else _ => destruct b
  | |- forall v : val, Mem.load _ _ _ _ = Some v -> _ => intros ? ?; evs
  | |- forall m1 : mem, Mem.store _ _ _ _ _ = Some m1 -> _ => let mm := fresh "mm" in let S := fresh "S" in intros mm S; ofs S; carry S;
      match type of S with Mem.store _ ?mc _ _ _ = Some _ => match goal with N : BhvStep.nvB none ?m0 mc |- _ =>
        let N' := fresh "N" in assert (N' : BhvStep.nvB none m0 mm /\ Ple (Mem.nextblock m0) (Mem.nextblock mm))
          by (split; [ eapply BhvStep.nvB_trans; [ exact N | eapply BhvStep.nvB_store_c; [ exact S | first [ exact I | assumption ] ] | ] | ];
              rewrite ?(Mem.nextblock_store _ _ _ _ _ _ S); first [ assumption | apply Ple_refl ]);
        destruct N' as (N' & ?); clear N end end; clear S; evs end.
Theorem loop_vals : forall m m' a t1 vr, cur m -> Mem.load Mint32 m Ob (oo + 332) = Some (Vint (Int.repr a)) -> 0 <= a <= 6 -> TabDef.TABS ge m ->
  (forall fn t m1 vr, nth_error acts (Z.to_nat a) = Some fn -> eval_funcall function_entry2 ge m (Internal fn) [] t m1 vr -> cur m1) ->
  eval_funcall function_entry2 ge m (Internal BA.f_bhv_cannon_base_loop) [] t1 m' vr ->
  exists n fn t2 vr2 m1, nth_error acts n = Some fn /\ eval_funcall function_entry2 ge m (Internal fn) [] t2 m1 vr2 /\ BhvStep.nvB none m1 m'.
Proof.
  intros m m' a t1 vr Lc La Ra TB Hcur Ev.
  pose proof Sco as Sco'. change (Genv.find_symbol ge BA._gCurrentObject = Some bco) in Sco'.
  fstart BA.f_bhv_cannon_base_loop. gc. callee Fcaf m1 EV.
  destruct (caf_run ge Hcenv Ob bco bt oo Sco Hoo Nco Fact m a _ m1 _ Lc La Ra (fun z v L => read_can ge bt Sbt m z v TB L) EV) as (fn & t2 & vr2 & Hn & E2).
  assert (Lc1 : cur m1) by exact (Hcur _ _ _ _ Hn E2).
  pose proof (BhvStep.nvB_refl none m1) as N.
  gc. intros v Lv. evs.
  destruct v; evs; repeat first [ progress gc | wk ].
  all: unfold Post; evs; exists (Z.to_nat a), fn, t2, vr2, m1; split; [ exact Hn | split; [ exact E2 | assumption ] ].
Qed.
End VALS.
