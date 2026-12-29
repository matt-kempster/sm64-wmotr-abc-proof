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
  exists fn t2 vr2 m1, nth_error acts (Z.to_nat a) = Some fn /\ eval_funcall function_entry2 ge m (Internal fn) [] t2 m1 vr2 /\ BhvStep.nvB none m1 m'.
Proof.
  intros m m' a t1 vr Lc La Ra TB Hcur Ev.
  pose proof Sco as Sco'. change (Genv.find_symbol ge BA._gCurrentObject = Some bco) in Sco'.
  fstart BA.f_bhv_cannon_base_loop. gc. callee Fcaf m1 EV.
  destruct (caf_run ge Hcenv Ob bco bt oo Sco Hoo Nco Fact m a _ m1 _ Lc La Ra (fun z v L => read_can ge bt Sbt m z v TB L) EV) as (fn & t2 & vr2 & Hn & E2).
  assert (Lc1 : cur m1) by exact (Hcur _ _ _ _ Hn E2).
  pose proof (BhvStep.nvB_refl none m1) as N.
  gc. intros v Lv. evs.
  destruct v; evs; repeat first [ progress gc | wk ].
  all: unfold Post; evs; exists fn, t2, vr2, m1; split; [ exact Hn | split; [ exact E2 | assumption ] ].
Qed.
End VALS.

(* ---- 3. the site ---- *)
Definition can_sites : list NativeSweep.site := [(OW.CANS, 12%nat, BA._bhv_cannon_base_loop)].
Definition can_vmb (st : vst) : bool := negb (Pos.eqb (v_s st) OW.CANS) || (Nat.ltb (v_i st) 100
  && (if Nat.eqb (v_i st) 12 then match succs st with Some l => forallb (fun s => Pos.eqb (v_s s) OW.CANS && Nat.eqb (v_i s) 14) l | None => true end else true)).
Lemma can_vm : forallb can_vmb vm_tab = true. Proof. vm_compute. reflexivity. Qed.
Lemma can_ix : forall st, In st vm_tab -> v_s st = OW.CANS -> (v_i st < 100)%nat
  /\ (v_i st = 12%nat -> forall l st', succs st = Some l -> In st' l -> v_s st' = OW.CANS /\ v_i st' = 14%nat).
Proof.
  intros st Hin Es. pose proof (proj1 (forallb_forall _ _) can_vm st Hin) as A. unfold can_vmb in A.
  rewrite Es, Pos.eqb_refl in A. cbn [negb orb] in A. apply andb_prop in A as [A1 A2]. split; [ apply Nat.ltb_lt; exact A1 | ].
  intros E l st' Hl Hi. rewrite E, Nat.eqb_refl, Hl in A2. rewrite forallb_forall in A2. specialize (A2 st' Hi).
  apply andb_prop in A2 as [B1 B2]. split; [ apply Pos.eqb_eq; exact B1 | apply Nat.eqb_eq; exact B2 ].
Qed.
(* any state outside the special scripts, in the cannon's own region: NativeVals' value table asks one *)
Definition gst : vst := {| v_s := behavior_data._bhvSparkle; v_i := 8; v_k := [] |}.
Lemma gst_ok : existsb (Pos.eqb (v_s gst)) BhvStep.sp_scripts = false. Proof. vm_compute. reflexivity. Qed.
Lemma act_dm : forall n f fn, nth_error can_acts n = Some f -> nth_error acts n = Some fn -> (prog_defmap BA.prog) ! f = Some (Gfun (Internal fn)).
Proof.
  intros n f fn H1 H2. do 7 (destruct n as [| n]; [ cbn in H1, H2; injection H1 as <-; injection H2 as <-; vm_compute; reflexivity | ]).
  destruct n; discriminate H1.
Qed.
Lemma act_tab : forall n fn, nth_error acts n = Some fn -> exists f r, nth_error can_acts n = Some f
  /\ In (f, r, true) (NvTab.vt_of NvTab.vt0 NativeVals.nat_tab).
Proof.
  intros n fn H.
  assert (Hf : exists f, nth_error can_acts n = Some f).
  { destruct (nth_error can_acts n) as [f |] eqn:E; [ exists f; reflexivity | ]. apply nth_error_None in E.
    pose proof (proj1 (nth_error_Some acts n) ltac:(rewrite H; discriminate)) as L. cbn in E, L. lia. }
  destruct Hf as (f & Hf). exists f, true. split; [ exact Hf | ].
  assert (A : forallb (fun f => existsb (fun en => let '(f', r, p) := en in Pos.eqb f' f && r && p) (NvTab.vt_of NvTab.vt0 NativeVals.nat_tab)) can_acts = true)
    by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) A f (nth_error_In _ _ Hf)) as B. cbv beta in B.
  apply existsb_exists in B as ([[f' r] p] & Hin & E). apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  apply Pos.eqb_eq in E1. subst. exact Hin.
Qed.
Lemma dm_sOpenedCannonActions : exists gd, (prog_defmap BA.prog) ! BA._sOpenedCannonActions = Some gd. Proof. eexists. vm_compute. reflexivity. Qed.
Lemma dm_gMarioShotFromCannon : exists gd, (prog_defmap BA.prog) ! BA._gMarioShotFromCannon = Some gd. Proof. eexists. vm_compute. reflexivity. Qed.
Lemma dm_loop : (prog_defmap BA.prog) ! BA._bhv_cannon_base_loop = Some (Gfun (Internal BA.f_bhv_cannon_base_loop)).
Proof. vm_compute. reflexivity. Qed.
Definition ohs : list (ident * function) := [(BA._cur_obj_become_tangible, OH.f_cur_obj_become_tangible);
  (BA._cur_obj_become_intangible, OH.f_cur_obj_become_intangible); (BA._cur_obj_enable_rendering, OH.f_cur_obj_enable_rendering);
  (BA._cur_obj_disable_rendering, OH.f_cur_obj_disable_rendering); (BA._cur_obj_call_action_function, OH.f_cur_obj_call_action_function)].
Lemma ohs_dm : forall id f, In (id, f) ohs -> (prog_defmap OH.prog) ! id = Some (Gfun (Internal f)).
Proof. intros id f H. repeat (destruct H as [E | H]; [ injection E as <- <-; vm_compute; reflexivity | ]). destruct H. Qed.

Section CKEEP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Notation oc := (k * OW.OSZ).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation GR := (ObjInv.GR lp pool oc bcc nb0).
  Notation rg := (rgb lp CanMove.GX).

  Lemma Hpg : pool <> go. Proof. exact (ObjAlloc.sym_ne lp _ _ _ _ Hp Hgo ltac:(vm_compute; discriminate)). Qed.
  Lemma Hbg : bcc <> go. Proof. exact (ObjAlloc.sym_ne lp _ _ _ _ Hbcc Hgo ltac:(vm_compute; discriminate)). Qed.
  Lemma Hbp : bcc <> pool. Proof. exact (ObjAlloc.sym_ne lp _ _ _ _ Hbcc Hp ltac:(vm_compute; discriminate)). Qed.
  Lemma rg_ne : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) CanMove.GX = false -> ~ rg b.
  Proof. exact (CanMove.gx_ne lp). Qed.
  Lemma Hocr : 0 <= oc <= 145312. Proof. unfold OW.NSLOT, OW.OSZ in *. lia. Qed.

  (* a cannon's frame-start ghost at words 8.. : its trajectory state *)
  Lemma can8_of : forall g s, Pobjc g -> X g -> Vo g s -> In s vm_tab -> v_s s = OW.CANS -> (8 <= v_i s)%nat ->
    v_i s <> 14%nat /\ OW.can8 g pool oc
    /\ exists b o, Genv.find_symbol G OW.CANS = Some b /\ OW.ld32 g pool (oc + OW.O_CMD) = Some (Vptr b o)
       /\ 32 <= Ptrofs.unsigned o /\ OW.ccls (Ptrofs.unsigned o) = 2.
  Proof.
    intros g s HP HX ((b & Hb & L) & _) Hin Es H8. rewrite Es in Hb.
    destruct (can_ix s Hin Es) as (Lt & _).
    assert (Eo : Ptrofs.unsigned (Ptrofs.repr (4 * Z.of_nat (v_i s))) = 4 * Z.of_nat (v_i s))
      by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
    assert (L' : OW.ld32 g pool (oc + OW.O_CMD) = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (v_i s))))) by (unfold OW.ld32; rewrite CanMove.CM.load_eq; exact L).
    destruct HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hp in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Rr.
    pose proof (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k (proj1 (HXr g la rs HX S2 Rr))) as (_ & _ & _ & T & _).
    specialize (T b _ Hb L'). rewrite Eo in T.
    assert (E3 : OW.ccls (4 * Z.of_nat 14) = 3) by reflexivity.
    assert (N : v_i s <> 14%nat) by (intros E; rewrite E, E3 in T; exact T).
    assert (Ec : OW.ccls (4 * Z.of_nat (v_i s)) = 2).
    { unfold OW.ccls. destruct (Z.eqb_spec (4 * Z.of_nat (v_i s)) 0); [ lia | ]. destruct (Z.eqb_spec (4 * Z.of_nat (v_i s)) 28); [ lia | ].
      destruct (Z.leb_spec 32 (4 * Z.of_nat (v_i s))); [ | lia ]. destruct (Z.eqb_spec (4 * Z.of_nat (v_i s)) 56); [ lia | reflexivity ]. }
    rewrite Ec in T. split; [ exact N | split; [ exact T | ] ].
    exists b, (Ptrofs.repr (4 * Z.of_nat (v_i s))). rewrite Eo. split; [ exact Hb | split; [ exact L' | split; [ lia | exact Ec ] ] ].
  Qed.

  (* the ghost at word 12, and the way back to a frame-boundary ghost *)
  Lemma can_ghost : forall st g, v_s st0 = OW.CANS -> v_s st = OW.CANS -> v_i st = 12%nat ->
    ObjInv.GPs lp bm bc0 oc0 SafeB pool oc st0 X st g ->
    exists s, In s vm_tab /\ ObjInv.R8n s /\ Pobjc g /\ Vo g s /\ X g
      /\ forall g1, Pobjc g1 -> Vo g1 s -> X g1 -> ObjInv.GPR8 lp bm bc0 oc0 SafeB pool oc st0 X g1.
  Proof.
    intros st g E0 Es Ei HG. destruct Hst0 as (s0 & Es0 & Hin0). subst s0.
    destruct HG as [(Ok & HP & HV & HX) | [((E & _) & _) | [(_ & E & _) | [(_ & _ & HP & HV & HX) | (_ & _ & E & _)]]]].
    - destruct (Ok E0) as (Ec & _). pose proof (ObjInv.creg2 st st0 (eq_sym Ec) ltac:(rewrite Ei; lia)) as H8.
      destruct (can8_of g st0 HP HX HV Hin0 E0 H8) as (N14 & _).
      assert (R : ObjInv.R8n st0) by exact (conj E0 (conj H8 N14)).
      exists st0. split; [ exact Hin0 | split; [ exact R | split; [ exact HP | split; [ exact HV | split; [ exact HX | ] ] ] ] ].
      intros g1 A B C. left. exact (conj R (conj A (conj B C))).
    - exfalso. rewrite Es in E. vm_compute in E. discriminate E.
    - exfalso. rewrite E in Ei. discriminate Ei.
    - exists ObjInv.s8. split; [ exact ObjInv.s8_tab | split; [ exact ObjInv.s8_R8n | split; [ exact HP | split; [ exact HV | split; [ exact HX | ] ] ] ] ].
      intros g1 A B C. right. exact (conj A (conj B C)).
    - exfalso. rewrite E in Ei. discriminate Ei.
  Qed.

  (* ---- the ghost follows the native ---- *)
  Definition W (b : block) (z : Z) : Prop := (b = pool /\ CHr (z - oc)) \/ rg b.
  Definition RQ : reg := fun b _ => rg b.
  Lemma rq_ne : forall b z, RQ b z -> b <> pool /\ b <> go.
  Proof.
    intros b z R. split; intros ->; [ exact (rg_ne _ _ Hp ltac:(vm_compute; reflexivity) R) | exact (rg_ne _ _ Hgo ltac:(vm_compute; reflexivity) R) ].
  Qed.
  Lemma cr_w : forall b z, CanRun.CR pool oc RQ b z -> W b z.
  Proof. intros b z [H | H]; [ left; exact H | right; exact H ]. Qed.
  Lemma w_vm : forall b z, W b z -> b <> bcc /\ ~ (b = pool /\ oc + OW.O_CMD <= z < oc + OW.O_CMD + 42).
  Proof.
    intros b z [(-> & H) | R].
    - split; [ exact (not_eq_sym Hbp) | ]. intros (_ & Hz). unfold CHr, OW.O_CMD in *. lia.
    - split; [ intros ->; exact (rg_ne _ _ Hbcc ltac:(vm_compute; reflexivity) R) | ].
      intros (-> & _). exact (rg_ne _ _ Hp ltac:(vm_compute; reflexivity) R).
  Qed.
  Notation gn g m1 := (ObjRows.fol g m1 pool bcc (oc + OW.O_CMD) 42).

  Lemma gn_un : forall g m m1, GR g m -> fr (CanRun.CR pool oc RQ) m m1 -> BhvStep.pback m m1 ->
    Mem.unchanged_on (fun b z => ~ W b z) g (gn g m1).
  Proof.
    intros g m m1 (_ & U & PB & _) (_ & P) PB1. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Lg.
    pose proof (not_eq_sym Hbp) as Npb. assert (E42 : Z.of_nat 42 = 42) by reflexivity.
    constructor.
    - rewrite ObjRows.fol_nb. apply Ple_refl.
    - intros b o w p _ Hv'. rewrite ObjRows.fol_perm. unfold Mem.valid_block in Hv'.
      rewrite (PB1 b o w p (Plt_Ple_trans _ _ _ Hv' Lg)), (PB b o w p Hv'). tauto.
    - intros b o Hs Hr. pose proof (Mem.perm_valid_block _ _ _ _ _ Hr) as Vg.
      destruct (peq b bcc) as [-> | Hnb]; [ exact (ObjRows.fol_bc g m1 pool bcc (oc + OW.O_CMD) 42 Npb o) | ].
      assert (Hr' : Mem.perm m b o Cur Readable) by exact (proj2 (PB b o Cur Readable Vg) Hr).
      assert (Cm : ~ (b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 42) ->
                ZMap.get o ((Mem.mem_contents m1) !! b) = ZMap.get o ((Mem.mem_contents g) !! b)).
      { intros Nw. rewrite (Mem.unchanged_on_contents _ _ _ P b o (conj (Mem.perm_valid_block _ _ _ _ _ Hr') (fun K => Hs (cr_w b o K))) Hr').
        apply (Mem.unchanged_on_contents _ _ _ U); [ | exact Hr ].
        split; [ exact Hnb | ]. intros (E & H). apply Nw. split; [ exact E | unfold OW.O_CMD, OW.O_STK in *; lia ]. }
      destruct (peq b pool) as [-> | Hnp].
      + destruct (zle (oc + OW.O_CMD) o) as [L1 | L1]; [ destruct (zlt o (oc + OW.O_CMD + 42)) as [L2 | L2] | ].
        * apply (ObjRows.fol_pool_in g m1 pool bcc (oc + OW.O_CMD) 42 o). rewrite E42. lia.
        * rewrite (ObjRows.fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 42) by (rewrite E42; lia). apply Cm. lia.
        * rewrite (ObjRows.fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 42) by (rewrite E42; lia). apply Cm. lia.
      + rewrite (ObjRows.fol_other g m1 pool bcc (oc + OW.O_CMD) 42 b o Hnp Hnb). apply Cm. intros (E & _). exact (Hnp E).
  Qed.

  Lemma Dst0 : (List.length (v_k st0) <= 8)%nat.
  Proof. destruct Hst0 as (s0 & <- & Hin). destruct (BhvStep.st_facts s0 Hin) as (_ & _ & D & _). exact D. Qed.
  Lemma gn_nv : forall g m m1, GR g m -> BhvStep.nvB (NvTab.PVr lp m) m m1 -> BhvStep.nvB (NvTab.PVr lp g) g (gn g m1).
  Proof.
    intros g m m1 Hgr NV.
    destruct (ObjRows.sfr_nv lp bm SafeB go pool oc bcc bcc Hpg Hbp st0 nb0 X Hbg Hocr Dst0 g m m1 Hgr NV) as (PB & NC).
    pose proof (not_eq_sym Hbp) as Npb. assert (E42 : Z.of_nat 42 = 42) by reflexivity. assert (E40 : Z.of_nat 40 = 40) by reflexivity.
    split; [ intros b o w p Hb; rewrite <- (PB b o w p Hb), !ObjRows.fol_perm; tauto | ].
    intros b o Hb Hr Hne.
    assert (E : ZMap.get o ((Mem.mem_contents (gn g m1)) !! b)
              = ZMap.get o ((Mem.mem_contents (ObjRows.fol g m1 pool bcc (oc + OW.O_CMD) 40)) !! b)).
    { destruct (peq b bcc) as [-> | Hnb]; [ exact (eq_trans (ObjRows.fol_bc _ _ _ _ _ _ Npb o) (eq_sym (ObjRows.fol_bc _ _ _ _ _ _ Npb o))) | ].
      destruct (peq b pool) as [-> | Hnp].
      - destruct (zle (oc + OW.O_CMD) o) as [L1 | L1]; [ destruct (zlt o (oc + OW.O_CMD + 42)) as [L2 | L2] | ].
        + exfalso. apply Hne. apply ObjRows.fol_pool_in. rewrite E42. lia.
        + rewrite !ObjRows.fol_pool_out by (rewrite ?E42, ?E40; lia). reflexivity.
        + rewrite !ObjRows.fol_pool_out by (rewrite ?E42, ?E40; lia). reflexivity.
      - rewrite !ObjRows.fol_other by assumption. reflexivity. }
    rewrite E in Hne |- *. apply NC; [ exact Hb | | exact Hne ].
    apply ObjRows.fol_perm in Hr. apply ObjRows.fol_perm. exact Hr.
  Qed.

  Lemma gn_gr : forall g m m1, Pobjc g -> GR g m -> fr (CanRun.CR pool oc RQ) m m1 -> BhvStep.pback m m1 -> GR (gn g m1) m1.
  Proof.
    intros g m m1 HP Hgr F PB1. destruct F as (L1 & P).
    apply (ObjRows.fol_gr_n lp bm SafeB go pool oc bcc bcc Hpg Hbp nb0 X Hbg 42 g m m1 ltac:(cbn; lia) Hgr L1).
    intros b o Hb Hr.
    assert (Vm : Mem.valid_block m b).
    { destruct Hgr as (_ & Ugm & _). apply (Mem.valid_block_unchanged_on _ _ _ _ Ugm).
      destruct Hb as [-> | (-> & _)]; [ exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hbcc) | exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hp) ]. }
    assert (Hr0 : Mem.perm m b o Cur Readable) by exact (proj1 (PB1 b o Cur Readable Vm) Hr).
    split; [ exact Hr0 | ]. apply (Mem.unchanged_on_contents _ _ _ P b o); [ | exact Hr0 ].
    split; [ exact Vm | ]. intros K. destruct (w_vm b o (cr_w b o K)) as (N1 & N2).
    destruct Hb as [E | E]; [ exact (N1 E) | exact (N2 E) ].
  Qed.

  Lemma tab_ne : forallb (fun t => negb (Pos.eqb t BS._gCurBhvCommand) && negb (Pos.eqb t OLP._gObjectPool)) TabDef.tab_ids = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma tabs_gm : forall g m, Pobjc g -> GR g m -> TabDef.TABS G m.
  Proof.
    intros g m HP (_ & U & _). apply (TabDef.tabs_unch G _ g m U).
    - intros b (x & _ & Hs). exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hs).
    - intros b o (x & Hx & Hs). pose proof (proj1 (forallb_forall _ _) tab_ne x Hx) as A. cbv beta in A.
      apply andb_prop in A as [A1 A2]. apply negb_true_iff, Pos.eqb_neq in A1, A2.
      split; [ exact (ObjAlloc.sym_ne lp _ _ _ _ Hs Hbcc A1) | ]. intros (E & _). exact (ObjAlloc.sym_ne lp _ _ _ _ Hs Hp A2 E).
    - destruct HP as (_ & HP & _). exact (FfWorld.lvl_w_tabs _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HP))))))).
  Qed.

  (* the values the native stores: every pointer lies in each load-closed set *)
  Lemma act_vals : forall g s m n fn t m2 vr, In s vm_tab -> ObjInv.R8n s -> Pobjc g -> Vo g s -> X g -> GR g m ->
    Ple nb0 (Mem.nextblock m) -> BhvStep.cur go pool oc m -> nth_error acts n = Some fn ->
    eval_funcall function_entry2 G m (Internal fn) [] t m2 vr -> BhvStep.nvB (NvTab.PVr lp m) m m2.
  Proof.
    intros g s m n fn t m2 vr Hin (Es & H8 & N14) HP HV HX Hgr Hn Hc Hf Ev.
    assert (HI : ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc s nb0 X gst m).
    { split; [ exact Hn | split; [ exact Hc | split; [ | split ] ] ].
      - intros (E & _). vm_compute in E. discriminate E.
      - exact (ObjInv.hl_can s pool oc gst m Es).
      - exists g. split; [ | exact Hgr ]. left. split; [ | exact (conj HP (conj HV HX)) ]. intros _. split; [ | discriminate ].
        unfold ObjInv.creg, gst. cbn [v_i Nat.leb Nat.eqb]. destruct (Nat.leb_spec (v_i s) 6); [ lia | ].
        destruct (Nat.eqb_spec (v_i s) 7); [ lia | reflexivity ]. }
    destruct (act_tab n fn Hf) as (f & r & Hcf & Htab).
    destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_beh lp H12) (act_dm n f fn Hcf Hf)) as (bf & Sf & Ff).
    apply (NvTab.nvB_all lp m m2 SafeB (proj1 (NativeVals.inv_lc lp bm bc0 oc0 SafeB HSafeB_scr HSafeB_gsv go pool oc bcc s nb0 X Hgo Hp Hbcc m gst HI gst_ok))).
    intros S HS.
    exact (NativeVals.tab_vals lp H12 Hsq bm bc0 oc0 SafeB HSafeB_scr HSafeB_gsv go pool oc bcc s nb0 X Hgo Hp Hbcc m gst f r bf (Internal fn) t m2 vr
             HI gst_ok S HS Htab Sf Ff Ev).
  Qed.

  Lemma sound_rq : forall b z, LidReal.Qs lp b z -> RQ b z.
  Proof.
    intros b z (x & Hx & Hs). exists x. split; [ | exact Hs ].
    destruct Hx as [<- | [<- | []]]; [ left | right; left ]; reflexivity.
  Qed.

  (* one call of the native, from a trajectory state *)
  Lemma nat_run : forall g s m l d kk a p t0 t m1 vr, In s vm_tab -> ObjInv.R8n s -> Pobjc g -> Vo g s -> X g -> GR g m ->
    Ple nb0 (Mem.nextblock m) -> BhvStep.cur go pool oc m -> In l OW.cannon_lid_xyz ->
    OW.can_home m pool oc (fst (fst l)) (snd (fst l) - CANNON_DROP) (snd l) ->
    OW.can_pos m pool oc (fst (fst l) + d) (snd (fst l) - CANNON_DROP + CANNON_RISE * kk) (snd l + d) ->
    OW.can_apt m pool oc a p t0 -> OW.traj_b (Int.signed a) (Int.signed p) (Int.signed t0) d kk = true ->
    eval_funcall function_entry2 G m (Internal BA.f_bhv_cannon_base_loop) [] t m1 vr ->
    fr (CanRun.CR pool oc RQ) m m1 /\ BhvStep.nvB (NvTab.PVr lp m) m m1
    /\ exists a' d' kk', Mem.load Mint32 m1 pool (oc + OW.O_ACTION) = Some (Vint a')
       /\ OW.can_pos m1 pool oc (fst (fst l) + d') (snd (fst l) - CANNON_DROP + CANNON_RISE * kk') (snd l + d')
       /\ OW.traj_b (Int.signed a') (Int.signed (fst (ObjInv.post_apt a' p t0))) (Int.signed (snd (ObjInv.post_apt a' p t0))) d' kk' = true.
  Proof.
    intros g s m l d kk a p t0 t m1 vr Hin R HP HV HX Hgr Hn Hc Hl (Hx & Hy & Hz) (Px & Py & Pz) (La & Lp & Lt) Tr Ev.
    destruct (CanMove.traj_rng _ _ _ _ _ Tr) as (_ & _ & Ra).
    assert (Hoo : 0 <= oc /\ oc + 608 <= 4294967295) by (pose proof Hocr; lia).
    pose proof (ObjAlloc.cenv_of lp _ (linked12_LO_surface_load lp H12)) as Hcs.
    destruct dm_sOpenedCannonActions as (gds & Ds). destruct (linkorder_resolves_symbol lp _ _ _ (linked12_LO_beh lp H12) Ds) as (bt & Sbt).
    destruct dm_gMarioShotFromCannon as (gdg & Dg). destruct (linkorder_resolves_symbol lp _ _ _ (linked12_LO_beh lp H12) Dg) as (bsh & Ssh).
    assert (Fo : forall id f, In (id, f) ohs -> is_fn G id f)
      by (intros id f I; exact (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) (ohs_dm id f I))).
    assert (Fact : forall n f fn, nth_error can_acts n = Some f -> nth_error acts n = Some fn -> is_fn G f fn)
      by (intros n f fn A B; exact (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12) (act_dm n f fn A B))).
    assert (Ftan : is_fn G BA._cur_obj_become_tangible OH.f_cur_obj_become_tangible) by (apply Fo; left; reflexivity).
    assert (Fitn : is_fn G BA._cur_obj_become_intangible OH.f_cur_obj_become_intangible) by (apply Fo; do 1 right; left; reflexivity).
    assert (Fenr : is_fn G BA._cur_obj_enable_rendering OH.f_cur_obj_enable_rendering) by (apply Fo; do 2 right; left; reflexivity).
    assert (Fdir : is_fn G BA._cur_obj_disable_rendering OH.f_cur_obj_disable_rendering) by (apply Fo; do 3 right; left; reflexivity).
    assert (Fcaf : is_fn G BA._cur_obj_call_action_function OH.f_cur_obj_call_action_function) by (apply Fo; do 4 right; left; reflexivity).
    assert (Hsnd : forall va mm v mm', Mem.load Mint32 mm go 0 = Some (Vptr pool (Ptrofs.repr oc)) ->
              calls G BA._cur_obj_play_sound_2 va mm v mm' -> fr RQ mm mm').
    { intros va mm v mm' L C. eapply fr_impl; [ intros b z _; apply sound_rq | ].
      exact (LidReal.snd_real lp H12 pool go Hgo oc Hoo va mm v mm' L C). }
    assert (Qsh : forall z, RQ bsh z) by (intros z; exists BA._gMarioShotFromCannon; split; [ right; right; left; reflexivity | exact Ssh ]).
    pose proof (not_eq_sym Hpg) as Nco. pose proof (tabs_gm g m HP Hgr) as TB.
    assert (La' : Mem.load Mint32 m pool (oc + 332) = Some (Vint (Int.repr (Int.signed a)))) by (rewrite Int.repr_signed; exact La).
    assert (Ra6 : 0 <= Int.signed a <= 6) by lia.
    set (P := place l d kk). set (H := place l 0 0).
    assert (HPos : PosIs pool oc m (fst (fst P)) (snd (fst P)) (snd P)) by exact (conj Px (conj Py Pz)).
    assert (HHome : HomeIs pool oc m (fst (fst H)) (snd (fst H)) (snd H)).
    { unfold H, place, HomeIs. cbn [fst snd]. rewrite !Z.mul_0_r, !Z.add_0_r. exact (conj Hx (conj Hy Hz)). }
    destruct (loop_ok G Hcs pool go bt oc Hgo Sbt Hoo Nco Fact RQ rq_ne Hsnd Ftan Fitn Fenr Fdir Fcaf bsh Ssh Qsh m m1 (Int.signed a) t vr t0 P H
                Hc Lt HPos HHome La' Ra6 TB Ev) as (F & a' & P' & HA & La1 & HP1).
    split; [ exact F | ].
    assert (Af : forall fn t2 m2 vr2, nth_error acts (Z.to_nat (Int.signed a)) = Some fn -> eval_funcall function_entry2 G m (Internal fn) [] t2 m2 vr2 ->
              fr (CanRun.CR pool oc RQ) m m2).
    { intros fn t2 m2 vr2 A B.
      exact (proj1 (acts_ok G Hcs pool go oc Hgo Hoo Nco RQ rq_ne Hsnd Ftan Fitn Fenr Fdir bsh Ssh Qsh m m2 (Int.signed a) fn t2 vr2 t0 P H Hc Lt HPos HHome La' Ra6 A B)). }
    split.
    - destruct (loop_vals G Hcs pool go bt oc Hgo Sbt Hoo Nco Fact Fcaf m m1 (Int.signed a) t vr Hc La' Ra6 TB
                  (fun fn t2 m2 vr2 A B => cr_keep pool go oc Nco RQ rq_ne m m2 _ _ _ _ (Af fn t2 m2 vr2 A B) (or_introl eq_refl) Hc) Ev)
        as (fn & t2 & vr2 & m2 & Hf & Ev2 & N2).
      refine (BhvStep.nvB_trans _ _ _ _ (act_vals g s m _ fn t2 m2 vr2 Hin R HP HV HX Hgr Hn Hc Hf Ev2) _ (proj1 (Af fn t2 m2 vr2 Hf Ev2))).
      exact (NvTab.nvB_mono _ _ _ _ (fun b (K : none b) => False_ind _ K) N2).
    - destruct (traj_step l a p t0 d kk a' P' Hl Tr HA) as (d' & kk' & EP & T'). subst P'.
      exists a', d', kk'. split; [ exact La1 | split; [ exact HP1 | exact T' ] ].
  Qed.

  Lemma poke_un' : forall m b z v, Mem.unchanged_on (fun b' o => ~ (b' = b /\ z <= o < z + 4)) (poke m b z v) m.
  Proof using Type. intros m b z v. constructor; [ apply Ple_refl | intros; reflexivity | intros b' o H _; exact (eq_sym (poke_out m b z v b' o H)) ]. Qed.

  Theorem can_keep : BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam (v_s st0)) can_sites.
  Proof.
    intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ _ _ _ _ Hs Hff Hev.
    apply NativeSweep.nsite_in_ex in Hn. destruct Hn as [E | []]. injection E as Es Ei Ef. symmetry in Es, Ei. subst fid.
    assert (E0 : v_s st0 = OW.CANS) by exact (proj1 (ObjFamily.Qfam_id2 (v_s st0) st OW.CANS ltac:(right; left; reflexivity) HQ) Es).
    destruct HI as (Hn0 & Hc & _ & _ & g & HGs & Hgr).
    destruct (can_ghost st g E0 Es Ei HGs) as (s & Hins & R & HP & HVg & HX & Back).
    destruct (can8_of g s HP HX HVg Hins (proj1 R) (proj1 (proj2 R))) as (_ & C0 & Hcmd).
    pose proof C0 as (x & y & z & d & kk & a & p & t0 & Hl & HH & HPo & HA & Tr).
    assert (Ff : fd = Internal BA.f_bhv_cannon_base_loop)
      by exact (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12) dm_loop bfn fd Hs Hff). subst fd.
    assert (Vp : Mem.valid_block g pool) by exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hp).
    (* g's cells below the VM's, read in m *)
    assert (Rd : forall gg mm ch off, GR gg mm -> Mem.valid_block gg pool -> off + size_chunk ch <= OW.O_CMD ->
              Mem.load ch mm pool (oc + off) = Mem.load ch gg pool (oc + off)).
    { intros gg mm ch off Hg V L. apply (ObjRows.ld_gr lp go pool oc bcc Hpg Hbp nb0 gg mm ch (oc + off) Hg V). left. clear - L. lia. }
    assert (Rm : forall ch off v, off + size_chunk ch <= OW.O_CMD -> Mem.load ch g pool (oc + off) = Some v -> Mem.load ch m pool (oc + off) = Some v)
      by (intros ch off v L E; rewrite (Rd g m ch off Hgr Vp L); exact E).
    assert (HHm : OW.can_home m pool oc x (y - CANNON_DROP) z)
      by (destruct HH as (A & B & C); (split; [ | split ]); (apply Rm; [ vm_compute; discriminate | assumption ])).
    assert (HPm : OW.can_pos m pool oc (x + d) (y - CANNON_DROP + CANNON_RISE * kk) (z + d))
      by (destruct HPo as (A & B & C); (split; [ | split ]); (apply Rm; [ vm_compute; discriminate | assumption ])).
    assert (HAm : OW.can_apt m pool oc a p t0)
      by (destruct HA as (A & B & C); (split; [ | split ]); (apply Rm; [ vm_compute; discriminate | assumption ])).
    destruct (nat_run g s m (x, y, z) d kk a p t0 t m1 vres Hins R HP HVg HX Hgr Hn0 Hc Hl HHm HPm HAm Tr Hev)
      as (F & NV1 & a' & d' & kk' & La1 & HP1 & Tr1). cbn [fst snd] in HP1.
    pose proof (gn_un g m m1 Hgr F (proj1 NV1)) as Ug. pose proof (gn_nv g m m1 Hgr NV1) as Ng.
    pose proof (gn_gr g m m1 HP Hgr F (proj1 NV1)) as Hgr1.
    set (n0 := gn g m1) in *. assert (NB0 : Mem.nextblock n0 = Mem.nextblock g) by apply ObjRows.fol_nb. clearbody n0.
    assert (Vn : Mem.valid_block n0 pool) by (unfold Mem.valid_block in *; rewrite NB0; exact Vp).
    (* the tail's timer step, on the ghost *)
    set (pt := ObjInv.post_apt a' p t0) in *.
    assert (Ep : exists p1 t1, pt = (p1, t1)) by (exists (fst pt), (snd pt); apply surjective_pairing).
    destruct Ep as (p1 & t1 & Ept). rewrite Ept in Tr1. cbn [fst snd] in Tr1.
    set (g0 := poke n0 pool (oc + OW.O_PREVACT) (Vint p1)). set (g1 := poke g0 pool (oc + OW.O_TIMER) (Vint t1)).
    assert (NoP : forall ch off, 0 <= off -> off + size_chunk ch <= OW.O_CMD -> (forall i, off <= i < off + size_chunk ch -> ~ CHr i) ->
              Mem.load ch n0 pool (oc + off) = Mem.load ch g pool (oc + off)).
    { intros ch off A B C. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Ug Vp). intros i Hi [(_ & K) | K].
      - apply (C (i - oc)); [ lia | exact K ].
      - exact (rg_ne _ _ Hp ltac:(vm_compute; reflexivity) K). }
    assert (N0 : forall ch off, off + size_chunk ch <= OW.O_CMD -> Mem.load ch n0 pool (oc + off) = Mem.load ch m1 pool (oc + off))
      by (intros ch off L; symmetry; exact (Rd n0 m1 ch off Hgr1 Vn L)).
    assert (P1 : forall ch off, (off + size_chunk ch <= OW.O_PREVACT \/ OW.O_PREVACT + 4 <= off) -> (off + size_chunk ch <= OW.O_TIMER \/ OW.O_TIMER + 4 <= off) ->
              Mem.load ch g1 pool (oc + off) = Mem.load ch n0 pool (oc + off)).
    { intros ch off A B. unfold g1. rewrite (Mem.load_unchanged_on_1 _ _ _ ch _ _ (poke_un g0 pool (oc + OW.O_TIMER) (Vint t1)) Vn)
        by (intros i Hi (_ & K); lia).
      apply (Mem.load_unchanged_on_1 _ _ _ ch _ _ (poke_un n0 pool (oc + OW.O_PREVACT) (Vint p1)) Vn). intros i Hi (_ & K). lia. }
    assert (Lnp : Mem.load Mint32 n0 pool (oc + OW.O_PREVACT) = Some (Vint p)).
    { rewrite NoP; [ exact (proj1 (proj2 HA)) | vm_compute; discriminate | vm_compute; discriminate | ].
      unfold CHr, OW.O_PREVACT, RAW_OFF. cbn [size_chunk]. intros i Hi. lia. }
    assert (Lnt : Mem.load Mint32 n0 pool (oc + OW.O_TIMER) = Some (Vint t0)).
    { rewrite NoP; [ exact (proj2 (proj2 HA)) | vm_compute; discriminate | vm_compute; discriminate | ].
      unfold CHr, OW.O_TIMER, RAW_OFF. cbn [size_chunk]. intros i Hi. lia. }
    assert (L0t : Mem.load Mint32 g0 pool (oc + OW.O_TIMER) = Some (Vint t0)).
    { unfold g0. rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ (poke_un n0 pool (oc + OW.O_PREVACT) (Vint p1)) Vn); [ exact Lnt | ].
      unfold OW.O_PREVACT, OW.O_TIMER, RAW_OFF. cbn [size_chunk]. intros i Hi (_ & K). lia. }
    assert (Ln_a : Mem.load Mint32 n0 pool (oc + OW.O_ACTION) = Some (Vint a')) by (rewrite N0; [ exact La1 | vm_compute; discriminate ]).
    assert (An : OW.can_apt n0 pool oc a' p t0) by exact (conj Ln_a (conj Lnp Lnt)).
    assert (A1 : OW.can_apt g1 pool oc a' p1 t1).
    { split; [ | split ].
      - rewrite P1; [ exact Ln_a | left; vm_compute; discriminate | left; vm_compute; discriminate ].
      - unfold g1. rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ (poke_un g0 pool (oc + OW.O_TIMER) (Vint t1)) Vn).
        + exact (poke_ld n0 pool (oc + OW.O_PREVACT) (Vint p1) _ Lnp).
        + unfold OW.O_PREVACT, OW.O_TIMER, RAW_OFF. cbn [size_chunk]. intros i Hi (_ & K). lia.
      - exact (poke_ld g0 pool (oc + OW.O_TIMER) (Vint t1) _ L0t). }
    assert (HP2 : OW.can_pos g1 pool oc (x + d') (y - CANNON_DROP + CANNON_RISE * kk') (z + d')).
    { destruct HP1 as (A & B & C). (split; [ | split ]); (rewrite P1; [ rewrite N0; [ assumption | vm_compute; discriminate ] | left; vm_compute; discriminate | left; vm_compute; discriminate ]). }
    assert (HH2 : OW.can_home g1 pool oc x (y - CANNON_DROP) z).
    { destruct HH as (A & B & C).
      (split; [ | split ]); (rewrite P1; [ rewrite NoP; [ assumption | vm_compute; discriminate | vm_compute; discriminate | ]
        | left; vm_compute; discriminate | right; vm_compute; discriminate ]);
        unfold CHr, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, RAW_OFF; cbn [size_chunk]; intros i Hi; lia. }
    assert (C1 : OW.can8 g1 pool oc) by (exists x, y, z, d', kk', a', p1, t1; exact (conj Hl (conj HH2 (conj HP2 (conj A1 Tr1))))).
    assert (N01 : BhvStep.nvB none n0 g1).
    { refine (BhvStep.nvB_trans _ _ _ _ (poke_nv n0 pool (oc + OW.O_PREVACT) (Vint p1) p1 eq_refl) (poke_nv g0 pool (oc + OW.O_TIMER) (Vint t1) t1 eq_refl) _). apply Ple_refl. }
    assert (N10 : BhvStep.nvB none g1 n0).
    { refine (BhvStep.nvB_trans _ _ _ _ (poke_back g0 pool (oc + OW.O_TIMER) (Vint t1) t0 L0t) (poke_back n0 pool (oc + OW.O_PREVACT) (Vint p1) p Lnp) _). apply Ple_refl. }
    assert (CHg : CanMove.CH lp pool k (NvTab.PVr lp g) g g1).
    { split; [ | split; [ | exact NB0 ] ].
      - refine (Mem.unchanged_on_trans _ g n0 g1 (Mem.unchanged_on_implies _ _ _ _ Ug _) _).
        + intros b o (A & B) _ [(-> & K) | K]; [ | exact (B K) ]. apply A. split; [ reflexivity | ]. unfold CanMove.CHole, CHr in *. lia.
        + refine (Mem.unchanged_on_trans _ n0 g0 g1 (Mem.unchanged_on_implies _ _ _ _ (poke_un n0 pool (oc + OW.O_PREVACT) (Vint p1)) _)
                    (Mem.unchanged_on_implies _ _ _ _ (poke_un g0 pool (oc + OW.O_TIMER) (Vint t1)) _));
            intros b o (A & _) _ (-> & K); apply A; (split; [ reflexivity | ]);
            unfold CanMove.CHole, OW.O_PREVACT, OW.O_TIMER, RAW_OFF in *; lia.
      - refine (BhvStep.nvB_trans _ _ _ _ Ng (NvTab.nvB_mono _ _ _ _ (fun b (K : none b) => False_ind _ K) N01) _). rewrite NB0. apply Ple_refl. }
    pose proof HP as ((_ & _ & HM) & Hphi & _).
    assert (LCS : NvTab.LC lp g SafeB).
    { split; [ exact HSafeB_gsv | split; [ exact HSafeB_scr | split ] ].
      - exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g HM).
      - intros b ofs b' o' Hb L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' HM Hb L). }
    assert (PVc : forall gp, closed_by gp g -> (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
              forall b, NvTab.PVr lp g b -> gp b <> None).
    { intros gp Hcl Hsy b Hb. apply (Hb (fun b => gp b <> None)).
      split; [ intros x' b' _ Hs'; exact (Hsy x' b' Hs') | split; [ intros b' (id & _ & Hs'); exact (Hsy id b' Hs') | split ] ].
      - intros b0 Hb'. destruct (gp b0) as [[b1 d0] |] eqn:E; [ | contradiction ]. exact (closed_valid_mapped _ _ _ _ _ Hcl E).
      - intros b0 ofs b' o' Hb' L. exact (closed_load gp g Mptr b0 _ _ Hcl Hb' L). }
    assert (HPg : Pobjc g1).
    { refine (CanMove.can_move_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym pool k Hp Hk (NvTab.PVr lp g) g g1 CHg HP _ Hcmd C0 C1 (fun b K => K SafeB LCS) PVc).
      intros la rs Sl Rr. exact (proj1 (HXr g la rs HX Sl Rr)). }
    assert (HV1 : Vo g1 s) by exact (CanMove.h_vo lp pool k Hp (NvTab.PVr lp g) g g1 CHg s (proj1 (proj2 (proj2 (BhvStep.st_facts s Hins)))) HVg).
    assert (HX1 : X g1).
    { apply (HXt g g1 HP HPg); [ exact (CanMove.h_rings lp pool k Hp (NvTab.PVr lp g) g g1 CHg) | exact (CanMove.h_cmd lp pool k Hp (NvTab.PVr lp g) g g1 CHg)
        | exact (CanMove.h_tsa lp pool k Hp (NvTab.PVr lp g) g g1 CHg) | exact (CanMove.h_sfr lp bm pool k Hp (NvTab.PVr lp g) g g1 CHg Hphi) | exact HX ]. }
    pose proof (Back g1 HPg HV1 HX1) as HB.
    assert (HN : ObjInv.GPN lp bm bc0 oc0 SafeB pool oc st0 X n0).
    { exists g1, a', p, t0. split; [ exact HB | split; [ | split; [ reflexivity | split; [ exact An | split; [ | exact N10 ] ] ] ] ].
      - refine (Mem.unchanged_on_trans _ g1 g0 n0 (Mem.unchanged_on_implies _ _ _ _ (poke_un' g0 pool (oc + OW.O_TIMER) (Vint t1)) _)
                  (Mem.unchanged_on_implies _ _ _ _ (poke_un' n0 pool (oc + OW.O_PREVACT) (Vint p1)) _));
          intros b o A _ (-> & K); apply A; (split; [ reflexivity | lia ]).
      - fold pt. rewrite Ept. exact A1. }
    destruct F as (L1 & U1).
    assert (Go1 : BhvStep.cur go pool oc m1).
    { exact (cr_keep pool go oc (not_eq_sym Hpg) RQ rq_ne m m1 _ _ _ _ (conj L1 U1) (or_introl eq_refl) Hc). }
    split.
    - intros l st' Hsu Hin. destruct (proj2 (can_ix st Hst Es) Ei l st' Hsu Hin) as (Es' & Ei').
      split; [ exact (Ple_trans _ _ _ Hn0 L1) | split; [ exact Go1 | split; [ | split ] ] ].
      + intros (_ & K). exfalso. rewrite Ei' in K. clear - K. lia.
      + exact (ObjInv.hl_can st0 pool oc st' m1 E0).
      + exists n0. split; [ right; right; right; right; exact (conj E0 (conj Es' (conj Ei' HN))) | exact Hgr1 ].
    - destruct HV as ((b & Hb & L) & L2 & K).
      assert (Lb : Mem.load Mint32 m1 bcc 0 = Mem.load Mint32 m bcc 0).
      { apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U1 (BhvStep.valid_of_load _ _ _ _ _ L)). intros i _.
        split; [ exact (BhvStep.valid_of_load _ _ _ _ _ L) | ]. intros Kw. exact (proj1 (w_vm _ _ (cr_w _ _ Kw)) eq_refl). }
      assert (Lq : forall off, OW.O_CMD <= off -> off + 4 <= OW.O_CMD + 42 -> Mem.load Mint32 m1 pool (oc + off) = Mem.load Mint32 m pool (oc + off)).
      { intros off A B. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U1 (BhvStep.valid_of_load _ _ _ _ _ L2)). cbn [size_chunk]. intros i Hi.
        split; [ exact (BhvStep.valid_of_load _ _ _ _ _ L2) | ]. intros Kw. apply (proj2 (w_vm _ _ (cr_w _ _ Kw))). split; [ reflexivity | lia ]. }
      split; [ exists b; rewrite Lb; exact (conj Hb L) | split ].
      + rewrite Lq; [ exact L2 | vm_compute; discriminate | vm_compute; discriminate ].
      + intros n f Hf. pose proof (K n f Hf) as Kf. pose proof (proj1 (proj2 (proj2 (BhvStep.st_facts st Hst)))) as D8.
        assert (Lt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hf; discriminate).
        rewrite <- !Z.add_assoc in Kf |- *. rewrite Lq; [ exact Kf | | ]; clear - Lt D8; unfold OW.O_CMD, OW.O_STK; lia.
  Qed.
End CKEEP.
Lemma can_open : forallb (fun x => existsb (NativeSweep.site_eqb x) TurnTab.row_sites) can_sites = true.
Proof. vm_compute. reflexivity. Qed.
