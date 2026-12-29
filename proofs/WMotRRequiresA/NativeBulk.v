(* ======================================================================= *)
(* NativeBulk.v -- spawn-free natives of the calm scripts keep the objects  *)
(* step's invariant ObjInv.INVk (GOAL 2 objects): sites that leave          *)
(* NativeSweep.open_sites.                                                  *)
(*   W          one allowed store: into the running slot off ObjFrame.XBn,  *)
(*              the angle velocities and the delay timer, or into raw word  *)
(*              22 (oActiveParticleFlags, bytes 224..228) of listed slot k2 *)
(*              (Mario's); a 4-byte int store stores no pointer             *)
(*   own_store / flag_store   the ghost takes the SAME store: Pobjc by      *)
(*              GsfrKeep.gsfr_pc / PreKeep.hole_pc                          *)
(*   chain_ghost   so a run whose stores are all W (WpKit.chain) keeps the  *)
(*              ghost, store by store.  No footprint of the whole run, no   *)
(*              value table and no intermediate memory is needed            *)
(*   idle_run   bhv_idle_water_wave_loop is such a run (WpKit's wp)         *)
(*   bulk_keep  native_res_on at bhvIdleWaterWave words 8, 12, 15           *)
(* The hypotheses are PostKeep.post_keep_flg's (ObjStep has them all).      *)
(* THE 45 OPEN SITES, and what of obj_w each can break (by reading).         *)
(*  A. 37 spawn: ow_surf_obj, if a surface still names the free slot handed   *)
(*     out (Unwired/NativeSpawn.v: spawn_step is proved but for that fact).   *)
(*   nothing else, generic script, all spawns through spawn_object (20):      *)
(*     bhvLeafParticleSpawner@2 bhvTriangleParticleSpawner@5                  *)
(*     bhvHorStarParticleSpawner@5 bhvVertStarParticleSpawner@5               *)
(*     bhvPlungeBubble@4 bhvBreathParticleSpawner@3 bhvFireParticleSpawner@7  *)
(*     bhvSmallWaterWave@20 bhvGoldenCoinSparkles@4 bhvOrangeNumber@7         *)
(*     bhvYellowCoin@6 bhvDirtParticleSpawner@3 bhvSnowParticleSpawner@2      *)
(*     bhvMistCircParticleSpawner@2 bhvStarKeyCollectionPuffSpawner@5         *)
(*     bhvSparkleSpawn@3 bhvSmallParticle@6 bhvWaterDroplet@4                 *)
(*     bhvWaterSplash@6 / @9                                                  *)
(*   bhvObjectBubble@13, bhvHidden1UpInPoleSpawner@3: another spawn function  *)
(*   bhvHidden1UpInPole@11, bhv1UpWalking@10: object_step's stores            *)
(*   bhvYellowCoin@3, bhvCoinFormationSpawn@4: the interact type (hitbox)     *)
(*   bhvCoinFormation@5: the respawn word (ow_resp); ring 11 (ow_ter)         *)
(*   bhvNormalCap@6, bhvWingCap@5: the interact type; the cap's save cells    *)
(*   bhvBobombBuddyOpensCannon@16: the buddy's clauses, the camera            *)
(*   bhvHiddenRedCoinStar@2 / @5: the star's child and the coin count         *)
(*   bhvRedCoin@10: the coin's place and parent (ow_red, coin 2)              *)
(*   bhvCannonClosed@5 / @8: the lid's place; the cannon it spawns            *)
(*   bhvExclamationBox@8: ow_ter; it must also give nr9 / pl9 back            *)
(*   bhvMario@9: everything of Mario's                                        *)
(*  B. 8 spawn nothing:                                                       *)
(*   bhvPoleGrabbing@5: hitboxHeight (PreKeep.hole_pc excludes 508..512)      *)
(*   bhvRedCoin@5: only oRoom (416..420, a legal hole), but find_floor's      *)
(*     counters change too and hole_pc allows no global                       *)
(*   bhvRedCoin@7: parentObj and the interact type (ow_red, coin 2)           *)
(*   bhvNormalCap@2: the cap's save cells;  bhv1Up@11: stored values open     *)
(*   bhvHidden1UpInPoleTrigger@6: a store into another object's slot          *)
(*   bhvCannon@12: calls through a table;  bhvCannonClosed@10: loads surfaces *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab GsfrKeep BhvKeep
  SlotHole ObjInv ObjRows PreKeep StepFree TailRun ObjPhase NativeSweep PostKeep.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves LidReal.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module BA := SM64.Generated.behavior_actions.
Module PR := PreKeep.

Definition IWAVE : ident := behavior_data._bhvIdleWaterWave.
Notation bulk_sites := NativeSweep.idle_sites.

(* where a W store may land in the running slot *)
Definition OwnR (a b : Z) : Prop :=
  0 <= a /\ b <= OW.OSZ /\ (forall r, In r ObjFrame.XBn -> b <= fst r \/ snd r <= a) /\ (b <= 276 \/ 288 <= a) /\ (b <= 460 \/ 504 <= a).
Definition FlagR (i : Z) : Prop := 224 <= i < 228.
Definition nptr (ch : memory_chunk) (v : val) : Prop := forall P, BhvStep.cvok P ch v.

(* ---- the runs ---- *)
Ltac ownr := unfold OwnR, OW.OSZ, ObjFrame.XBn; repeat apply conj; try (cbn [size_chunk]; lia);
  let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; cbn [In] in Hr;
  repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd size_chunk]; lia | ]); destruct Hr.
Lemma and_int : forall ge m v1 v2 t2 v, sem_binary_operation ge Oand v1 tuint v2 t2 m = Some v ->
  classify_binarith tuint t2 = bin_case_i Unsigned -> exists i, v = Vint i.
Proof.
  intros ge m v1 v2 t2 v H E. cbn [sem_binary_operation] in H. unfold sem_and, sem_binarith in H. rewrite E in H.
  destruct (sem_cast v1 _ _ m) as [w1 |]; [ | discriminate H ]. destruct (sem_cast v2 _ _ m) as [w2 |]; [ | discriminate H ].
  destruct w1; try discriminate H; destruct w2; try discriminate H. injection H as <-. eexists; reflexivity.
Qed.

Lemma bop_and : forall ge m t2 v1 v2 (K : val -> Prop), classify_binarith tuint t2 = bin_case_i Unsigned ->
  (forall i, K (Vint i)) -> bop ge m Oand tuint t2 v1 v2 K.
Proof.
  intros ge m t2 v1 v2 K C H. unfold bop. destruct (classify_add tuint t2) as [ ? [|] | | | | ]; destruct v1, v2; cbn [ibin isp];
    repeat match goal with |- context [if ?c then _ else _] => destruct c | |- context [match szT ?t with _ => _ end] => destruct (szT t)
      | |- context [match ibin ?a ?b ?c with _ => _ end] => destruct (ibin a b c) end;
    first [ exact (H _) | (let j := fresh "j" in intros v E; destruct (and_int _ _ _ _ _ _ E C) as (j & ->); exact (H j)) ].
Qed.
Lemma cst_uu : forall m i (K : val -> Prop), K (Vint i) -> cst m (Vint i) tuint tuint K.
Proof. intros m i K H. unfold cst. cbn. first [ exact H | (intros v' E; cbn in E; injection E as <-; exact H) ]. Qed.
Lemma dm_idle : (prog_defmap BA.prog) ! BA._bhv_idle_water_wave_loop = Some (Gfun (Internal BA.f_bhv_idle_water_wave_loop)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cp : (prog_defmap OH.prog) ! OH._obj_copy_pos = Some (Gfun (Internal OH.f_obj_copy_pos)).
Proof. vm_compute. reflexivity. Qed.

Section RUNS.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
  Variables (pool go gmo : block) (o k2 : Z).
  Hypothesis Ho : 0 <= o /\ o + 608 <= 4294967295.
  Hypothesis Hk2 : 0 <= k2 < OW.NSLOT.
  Hypothesis Sg : Genv.find_symbol G OH._gCurrentObject = Some go.
  Hypothesis Sm : Genv.find_symbol G OH._gMarioObject = Some gmo.
  Hypothesis Npg : go <> pool.
  Hypothesis Npm : gmo <> pool.
  Definition W' (ch : memory_chunk) (b : block) (z : Z) (v : val) : Prop :=
    b = pool /\ nptr ch v
    /\ (OwnR (z - o) (z - o + size_chunk ch) \/ (ch = Mint32 /\ z = k2 * OW.OSZ + 224)).

  Lemma w_f : forall z v, OwnR (z - o) (z - o + 4) -> W' Mfloat32 pool z v.
  Proof using Type. intros z v R. split; [ reflexivity | split; [ exact (fun _ => I) | left; exact R ] ]. Qed.
  Lemma w_s : forall z v, OwnR (z - o) (z - o + 2) -> W' Mint16signed pool z v.
  Proof using Type. intros z v R. split; [ reflexivity | split; [ exact (fun _ => I) | left; exact R ] ]. Qed.

  (* one step of a run: a global whose address is known (gl), a known load (ldk), any other load or value *)
  Ltac r1 := first [ stp | (split; [ reflexivity | ]) | gl | ldk
    | (let v := fresh "v" in let E := fresh "E" in intros v E; match type of E with Mem.load _ _ _ _ = Some _ => idtac | Genv.find_symbol _ _ = Some _ => idtac | sem_binary_operation _ Oand _ tuint _ _ _ = Some _ =>
          let j := fresh "j" in destruct (and_int _ _ _ _ _ _ E eq_refl) as (j & ->); clear E
        | sem_binary_operation _ _ _ _ _ _ _ = Some _ => idtac
        | sem_cast (Vint ?i) tuint _ _ = Some ?w => assert (w = Vint i) by (cbv in E; congruence); subst w; clear E
        | sem_cast _ _ _ _ = Some _ => idtac | sem_unary_operation _ _ _ _ = Some _ => idtac end)
    | match goal with |- forall _ : val, wp _ _ _ _ _ _ => intro end
    | (match goal with |- dK ?x _ => is_var x; destruct x end; evs; try exact I) | (apply cond_any; evs)
    | (let x := fresh "o" in let b := fresh "bf" in intros x b; match type of b with bitfield => destruct b end)
    | apply cst_uu | (apply bop_and; [ reflexivity | intro ]) | (apply bop_any; intro) | (apply cst_any; intro) ]; evs.
  Lemma w_i : forall z i, z = k2 * OW.OSZ + 224 -> W' Mint32 pool z (Vint i).
  Proof using Type. intros z i E. split; [ reflexivity | split; [ | right; exact (conj eq_refl E) ] ]. exact (fun _ => I). Qed.
  Ltac cad S := repeat match type of S with context [Int.add (Int.repr ?a) (Int.repr ?b)] =>
    let r := eval vm_compute in (a + b) in replace (Int.add (Int.repr a) (Int.repr b)) with (Int.repr r) in S by (vm_compute; reflexivity) end.
  Ltac stf := let mm := fresh "mm" in let S := fresh "S" in let D := fresh "D" in intros mm S; cad S; ofs S;
    match goal with C : chain W' ?m0 ?mc |- _ => match type of S with Mem.store ?ch mc ?b ?z ?v = _ =>
      let Pw := fresh "Pw" in assert (Pw : W' ch b z v) by (first [ (first [ apply w_f | apply w_s ]; ownr) | (apply w_i; unfold OW.OSZ; lia) ]);
      pose proof (chain_snoc W' m0 mc mm ch b z v mm C Pw S) as D || pose proof (chain_snoc W' m0 mc ch b z v mm C Pw S) as D; clear Pw;
      (* the two global pointers are read again *)
      repeat match goal with K : Mem.load Mint32 _ ?b 0 = Some ?w |- _ =>
        lazymatch goal with _ : Mem.load Mint32 mm b 0 = Some w |- _ => fail | _ =>
          assert (Mem.load Mint32 mm b 0 = Some w) by (rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact K | left; assumption ]) end end;
      clear C S; evs end end.

  Lemma cp_run : forall c m t m' vr, 0 <= c /\ c + 608 <= 4294967295 ->
    eval_funcall function_entry2 G m (Internal OH.f_obj_copy_pos) [Vptr pool (Ptrofs.repr o); Vptr pool (Ptrofs.repr c)] t m' vr ->
    chain W' m m'.
  Proof.
    intros c m t m' vr Hc H. fstart OH.f_obj_copy_pos. pose proof (ch_nil W' m) as C.
    repeat first [ stf | r1 ]. unfold Post. evs. match goal with C : chain _ _ _ |- _ => exact C end.
  Qed.

  Lemma idle_run : forall m t m' vr,
    Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr o)) ->
    Mem.load Mint32 m gmo 0 = Some (Vptr pool (Ptrofs.repr (k2 * OW.OSZ))) ->
    eval_funcall function_entry2 G m (Internal BA.f_bhv_idle_water_wave_loop) [] t m' vr -> chain W' m m'.
  Proof.
    intros m t m' vr Lg Lm H.
    assert (Kc : 0 <= k2 * OW.OSZ /\ k2 * OW.OSZ + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    assert (LO : forall b m1, b <> pool -> chain W' m m1 -> Mem.load Mint32 m1 b 0 = Mem.load Mint32 m b 0).
    { intros b m1 N C. apply (chain_load W'); [ | exact C ]. intros ch b' z v (-> & _). left. exact (fun E => N (eq_sym E)). }
    (* behavior_actions' own names for the two globals *)
    assert (Sg' : Genv.find_symbol G BA._gCurrentObject = Some go) by exact Sg.
    assert (Sm' : Genv.find_symbol G BA._gMarioObject = Some gmo) by exact Sm.
    fstart BA.f_bhv_idle_water_wave_loop. repeat r1.
    intros vr1 m1 (bl & fd & t1 & S1 & F1 & H1).
    rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_cp _ _ S1 F1) in H1.
    pose proof (cp_run _ _ _ _ _ Kc H1) as C. clear S1 F1 H1. evs.
    assert (Lg1 : Mem.load Mint32 m1 go 0 = Some (Vptr pool (Ptrofs.repr o))) by (rewrite (LO go m1 Npg C); exact Lg).
    assert (Lm1 : Mem.load Mint32 m1 gmo 0 = Some (Vptr pool (Ptrofs.repr (k2 * OW.OSZ)))) by (rewrite (LO gmo m1 Npm C); exact Lm).
    clear Lg Lm. repeat first [ stf | r1 ].
    all: unfold Post; evs; match goal with C : chain _ _ _ |- _ => exact C end.
  Qed.
End RUNS.

Section BULK.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Variables (go pool bcc : block) (k0 : Z).
  Notation oc := (k0 * OW.OSZ).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  (* (stated through an equation: `Hypothesis _ : In st0 vm_tab' costs 2 minutes) *)
  Hypothesis Hst0' : exists s, s = st0 /\ In s vm_tab.
  Lemma Hst0 : In st0 vm_tab.
  Proof using Hst0'. destruct Hst0' as (s & <- & H). exact H. Qed.
  Hypothesis Xr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k0 (nth i rs [])).
  Hypothesis Xs : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation INV := (ObjInv.INVk lp bm bc oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation Qk := (ObjFamily.Qfam (v_s st0)).
  Notation V := (BhvStep.vmc G bcc pool oc).
  Notation cur := (BhvStep.cur go pool oc).

  Lemma ne_sym : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    Pos.eqb id1 id2 = false -> b1 <> b2.
  Proof using Type.
    intros id1 id2 b1 b2 H1 H2 N E. subst b2. apply Pos.eqb_neq in N. exact (N (Genv.genv_vars_inj _ _ _ H1 H2)).
  Qed.
  Lemma pg : pool <> go. Proof. exact (ne_sym _ _ _ _ Hpool Hgo ltac:(vm_compute; reflexivity)). Qed.
  Lemma bp : bcc <> pool. Proof. exact (ne_sym _ _ _ _ Hbcc Hpool ltac:(vm_compute; reflexivity)). Qed.

  Variable k2 : Z.
  Hypothesis Hk2 : 0 <= k2 < OW.NSLOT.
  Definition W (ch : memory_chunk) (b : block) (z : Z) (v : val) : Prop :=
    b = pool /\ nptr ch v
    /\ (OwnR (z - oc) (z - oc + size_chunk ch) \/ (ch = Mint32 /\ z = k2 * OW.OSZ + 224)).

  Variable st : vst.
  Hypothesis Hst' : exists s, s = st /\ In s vm_tab.
  Lemma Hst : In st vm_tab.
  Proof using Hst'. destruct Hst' as (s & <- & H). exact H. Qed.
  Hypothesis HQ : Qk st.
  Hypothesis Hgen : existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false.

  Definition In2 (g : mem) : Prop := forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k2 (concat rs).
  Definition GH (g : mem) : Prop := Pobjc g /\ Vo g st0 /\ X g /\ In2 g.

  Lemma st_unch : forall (P : block -> Z -> Prop) ch m z v m1, Mem.store ch m pool z v = Some m1 ->
    (forall i, z <= i < z + size_chunk ch -> ~ P pool i) -> Mem.unchanged_on P m m1.
  Proof using Type. intros P ch m z v m1 S H. exact (Mem.store_unchanged_on _ _ _ _ _ _ _ S H). Qed.

  Lemma own_store : forall g ch z v g1, GH g -> nptr ch v -> OwnR (z - oc) (z - oc + size_chunk ch) ->
    Mem.store ch g pool z v = Some g1 -> GH g1.
  Proof.
    intros g ch z v g1 (HP & HV & HX & H2) Nv (R1 & R2 & R3 & R4 & R5) S.
    assert (NB : Mem.nextblock g1 = Mem.nextblock g) by exact (Mem.nextblock_store _ _ _ _ _ _ S).
    assert (U : Mem.unchanged_on (BhvStep.SFPn lp go pool oc g) g g1).
    { apply (st_unch _ _ _ _ _ _ S). intros i Hi H. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB, ObjSelf.own, ObjSelf.obad in H.
      rewrite (PR.Uj k0 Hk0) in H. destruct H as [(_ & [H | (r & Hr & H)]) | [E | (E & _)]].
      - apply H. unfold OW.OSZ, ObjFrame.OSZ in *. lia.
      - destruct (R3 r Hr); lia.
      - exact (pg E).
      - exact (E eq_refl). }
    assert (UA : Mem.unchanged_on (BhvStep.AVP pool oc) g g1).
    { apply (st_unch _ _ _ _ _ _ S). intros i Hi (_ & H). lia. }
    assert (NV : BhvStep.nvB (NvTab.PVr lp g) g g1) by exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ S (Nv _)).
    assert (HP1 : Pobjc g1) by exact (GsfrKeep.gsfr_pc lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv
      go pool k0 st0 st Hpool Hk0 g g1 HP HV (fun la rs Sl R => Xr g la rs HX Sl R) HQ Hgen U NV (fun _ => UA) NB).
    pose proof (GsfrKeep.rings1 lp go pool k0 st Hpool Hk0 g g1 U (fun _ => UA) NB) as Rng.
    pose proof (GsfrKeep.cmd1 lp go pool k0 st Hk0 g g1 U (fun _ => UA) NB) as Cmd.
    split; [ exact HP1 | split; [ | split ] ].
    - apply (PostKeep.vo_un lp pool oc g g1 st0 (PK.vm_depth st0 Hst0)); [ | exact HV ].
      apply (st_unch _ _ _ _ _ _ S). intros i Hi (_ & H). unfold OW.O_CMD in H. lia.
    - exact (Xs g g1 HP HP1 Rng Cmd (GsfrKeep.tsa1 lp go pool k0 Hpool g g1 U NB)
             (GsfrKeep.sfr1 lp go pool k0 Hpool g g1 U NB bm (proj1 (proj2 HP))) HX).
    - intros la rs Sl R. rewrite (Rng la Sl) in R. exact (H2 la rs Sl R).
  Qed.

  Lemma flag_store : forall g v g1, GH g -> nptr Mint32 v ->
    Mem.store Mint32 g pool (k2 * OW.OSZ + 224) v = Some g1 -> GH g1.
  Proof.
    intros g v g1 (HP & HV & HX & H2) Nv S.
    assert (NB : Mem.nextblock g1 = Mem.nextblock g) by exact (Mem.nextblock_store _ _ _ _ _ _ S).
    assert (B1 : forall i, FlagR i -> 0 <= i < OW.OSZ) by (unfold FlagR, OW.OSZ; intros; lia).
    assert (B2 : forall a b i, SlotHole.RDn a b -> a <= i < b -> ~ FlagR i) by (unfold FlagR, SlotHole.RDn; intros; lia).
    assert (B3 : forall a b i, SlotHole.SPW a b -> a <= i < b -> ~ FlagR i) by (unfold FlagR, SlotHole.SPW; intros; lia).
    assert (C : PR.CH pool k2 FlagR (fun _ => False) g g1).
    { split; [ | split; [ exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ S (Nv _)) | exact NB ] ].
      apply (st_unch _ _ _ _ _ _ S). intros i Hi H. apply H. unfold FlagR. cbn [size_chunk] in Hi. split; [ reflexivity | lia ]. }
    pose proof (PR.h_cmd pool k2 FlagR _ B1 B3 g g1 C) as Cmd.
    pose proof (PR.h_rings lp pool k2 Hpool FlagR _ B1 B3 g g1 C) as Rng.
    assert (Ld : forall ch off, off + size_chunk ch <= 224 \/ 228 <= off ->
              Mem.load ch g1 pool (k2 * OW.OSZ + off) = Mem.load ch g pool (k2 * OW.OSZ + off)).
    { intros ch off H. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk]. lia. }
    assert (KT : OW.can_traj G pool g k2 -> OW.can_traj G pool g1 k2).
    { apply (PR.traj_tr G pool g g1 k2); [ | exact (Cmd k2) | left ].
      - intros ch off Hin Hch. apply Ld. assert (Sz : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity). rewrite Sz.
        unfold O_POSX, O_POSY, O_POSZ, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, RAW_OFF in Hin. cbn [In] in Hin. lia.
      - intros off Hin. apply Ld. cbn [size_chunk]. unfold OW.O_ACTION, OW.O_PREVACT, OW.O_TIMER, RAW_OFF in Hin. cbn [In] in Hin. lia. }
    assert (HF : OW.flg_at G pool g k2 -> OW.flg_at G pool g1 k2).
    { apply (PR.h_flg lp pool k2 FlagR _ B1 B3 g g1 C). unfold FlagR. intros; lia. }
    assert (HTm : OW.runs G pool g k2 OW.WSPL = true ->
        Mem.load Mint32 g1 pool (k2 * OW.OSZ + OW.O_TIMER) = Mem.load Mint32 g pool (k2 * OW.OSZ + OW.O_TIMER))
        by (intros _; apply Ld; unfold OW.O_TIMER, RAW_OFF; cbn [size_chunk]; lia).
    assert (KF : SlotHole.fb0 g1 pool (k2 * OW.OSZ) = SlotHole.fb0 g pool (k2 * OW.OSZ)).
    { unfold SlotHole.fb0. rewrite Ld; [ reflexivity | unfold OW.O_FLAGS; cbn [size_chunk]; lia ]. }
    assert (HP1 : Pobjc g1).
    { refine (PR.hole_pc lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym pool k2 Hpool Hk2 FlagR (fun _ => False) B1 B2 B3 g g1 C HP
        H2 KT HF HTm KF _ (fun b (Hb : False) => False_ind _ Hb) (fun _ _ _ b (Hb : False) => False_ind _ Hb)).
      unfold FlagR. intros; lia. }
    split; [ exact HP1 | split; [ | split ] ].
    - apply (PostKeep.vo_un lp pool oc g g1 st0 (PK.vm_depth st0 Hst0)); [ | exact HV ].
      apply (st_unch _ _ _ _ _ _ S). intros i Hi (_ & H). cbn [size_chunk] in Hi. unfold OW.O_CMD, OW.OSZ in *. lia.
    - exact (Xs g g1 HP HP1 Rng Cmd (PR.h_tsa lp pool k2 Hpool FlagR _ g g1 C)
             (PR.h_sfr lp bm pool k2 Hpool FlagR _ g g1 C (proj1 (proj2 HP))) HX).
    - intros la rs Sl R. rewrite (Rng la Sl) in R. exact (H2 la rs Sl R).
  Qed.

  (* the real memory's side *)
  Definition RM (g m : mem) : Prop := GH g /\ Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on (BhvStep.Pfr pool oc bcc) g m
    /\ BhvStep.nvB (BhvStep.scr_b lp) g m.
  Definition JM (m : mem) : Prop := Ple nb0 (Mem.nextblock m) /\ cur m /\ V m st /\ exists g, RM g m.

  Lemma w_off : forall ch b z v, W ch b z v -> forall i, z <= i < z + size_chunk ch -> ~ oc + 460 <= i < oc + 504.
  Proof using Hk0 Hk2.
    intros ch b z v (_ & _ & [(_ & _ & _ & _ & R) | (-> & ->)]) i Hi; [ lia | ]. cbn [size_chunk] in Hi. unfold OW.OSZ in *. lia.
  Qed.

  Lemma one_store : forall m ch b z v m1, W ch b z v -> JM m -> Mem.store ch m b z v = Some m1 -> JM m1.
  Proof.
    intros m ch b z v m1 HW (Hn & Hc & HV & g & (HG & Hgn & U & NV)) S.
    pose proof (w_off _ _ _ _ HW) as Off. pose proof HW as (-> & Nv & HR).
    assert (Hv : Mem.valid_block g pool).
    { destruct HG as (_ & ((b & _ & L) & _) & _). exact (BhvStep.valid_of_load _ _ _ _ _ L). }
    destruct (ObjRows.gr_store _ _ g m _ _ _ _ m1 U NV Hv S) as (g1 & Sg & U1 & NV1).
    assert (LP : forall z', oc + 460 <= z' /\ z' + 4 <= oc + 504 -> Mem.load Mint32 m1 pool z' = Mem.load Mint32 m pool z').
    { intros z' H. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk].
      destruct (Z_le_gt_dec (z' + 4) z) as [A | A]; [ left; exact A | right ].
      destruct (Z_le_gt_dec (z + size_chunk ch) z') as [B | B]; [ exact B | exfalso ].
      pose proof (size_chunk_pos ch). apply (Off (Z.max z z')); lia. }
    split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact Hn | split; [ | split ] ].
    - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Hc | left; exact (fun E => pg (eq_sym E)) ].
    - destruct HV as ((b & Hb & L) & L2 & K). split; [ | split ].
      + exists b. split; [ exact Hb | ]. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | left; exact bp ].
      + rewrite LP; [ exact L2 | unfold OW.O_SIDX; lia ].
      + intros n f Hf. rewrite LP; [ exact (K n f Hf) | ].
        pose proof (PK.vm_depth st Hst) as D. pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite Hf; discriminate)) as D1.
        unfold OW.O_STK. lia.
    - exists g1. split; [ | split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg); exact Hgn | exact (conj U1 NV1) ] ].
      destruct HR as [R | (-> & ->)]; [ exact (own_store g ch z v g1 HG Nv R Sg) | exact (flag_store g v g1 HG Nv Sg) ].
  Qed.

  Theorem chain_ghost : forall m m1, chain W m m1 -> JM m -> JM m1.
  Proof. intros m m1 C. exact (chain_keep W JM m m1 (fun m0 ch b z v m2 HW HJ S => one_store m0 ch b z v m2 HW HJ S) C). Qed.
End BULK.

Theorem bulk_keep : forall lp {pf : ClearKeep.PFlag}, linked12 lp ->
  forall bm, Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm ->
  forall bc oc0 SafeB, Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc ->
  (forall b, BhvStep.scr_b lp b -> SafeB b) ->
  (forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol (lp_ge lp) x = Some b -> SafeB b) ->
  forall go pool bcc k,
  Genv.find_symbol (lp_ge lp) BS._gCurrentObject = Some go -> Genv.find_symbol (lp_ge lp) OLP._gObjectPool = Some pool ->
  Genv.find_symbol (lp_ge lp) BS._gCurBhvCommand = Some bcc -> 0 <= k < OW.NSLOT ->
  forall st0 nb0 (X0 : mem -> Prop), In st0 vm_tab ->
  (forall g la rs, X0 g -> Genv.find_symbol (lp_ge lp) OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs ->
     In k (concat rs) /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs []))) ->
  (forall g g1, ClearKeep.Pobjc lp bm bc oc0 SafeB g -> ClearKeep.Pobjc lp bm bc oc0 SafeB g1 ->
     (forall la, Genv.find_symbol (lp_ge lp) OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
     (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
     OW.tsa (lp_ge lp) g1 = OW.tsa (lp_ge lp) g -> StepFree.sfr (lp_ge lp) g g1 -> X0 g -> X0 g1) ->
  BhvStep.native_res_on lp pool (k * OW.OSZ) bcc (ObjInv.INVk lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 X0)
    (ObjFamily.Qfam (v_s st0)) bulk_sites.
Proof.
  intros lp pf H12 bm Hbm bc oc0 SafeB Hbc HS1 HS2 go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X0 Hst0 Xr Xs.
  intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ Hw Ho Ha _ Hs Hff Hev.
  apply NativeSweep.nsite_in_ex in Hn.
  assert (E2 : v_s st = IWAVE /\ fid = BA._bhv_idle_water_wave_loop).
  { unfold NativeSweep.idle_sites in Hn. apply in_map_iff in Hn as (i & E & _). injection E as E1 _ E3. exact (conj (eq_sym E1) (eq_sym E3)). }
  destruct E2 as (Es & ->).
  assert (Hgen : existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false) by (rewrite Es; vm_compute; reflexivity).
  rewrite (is_fn_of lp _ _ _ (linked12_LO_beh lp H12) dm_idle _ _ Hs Hff) in Hev.
  destruct HI as (Hn0 & Hc & _ & _ & g & HGs & Hgn & U & NV).
  assert (HG : ObjInv.GPo lp bm bc oc0 SafeB pool (k * OW.OSZ) st0 X0 g).
  { destruct HGs as [(_ & HG) | [(Hwp & _) | [(_ & E & _) | [(_ & (E & _) & _) | (_ & E & _)]]]];
      [ exact HG | rewrite (ObjInv.W_sp st Hwp) in Hgen; discriminate Hgen
        | subst st; cbn [v_s ObjInv.sL] in Hgen; rewrite ObjInv.P_sp in Hgen; discriminate Hgen
        | rewrite E, ObjInv.P_sp in Hgen; discriminate Hgen .. ]. }
  destruct HG as (HP & HVo & HX).
  pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
  rewrite Hp in S1. injection S1 as <-.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (k2 & Hin2 & Lg & _).
  assert (Hin2' : In k2 (concat rs)).
  { destruct (nth_in_or_default 0%nat rs []) as [Hi | Hi]; [ | rewrite Hi in Hin2; destruct Hin2 ].
    apply in_concat. exact (ex_intro _ _ (conj Hi Hin2)). }
  assert (Hk2 : 0 <= k2 < OW.NSLOT) by exact (BhvKeep.ring_rng g pool la rs k2 (ne_sym lp _ _ _ _ Hp S2 ltac:(vm_compute; reflexivity)) (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) Hin2').
  assert (Npg : go <> pool) by exact (ne_sym lp _ _ _ _ Hgo Hp ltac:(vm_compute; reflexivity)).
  assert (Npm : gmo <> pool) by exact (ne_sym lp _ _ _ _ S5 Hp ltac:(vm_compute; reflexivity)).
  assert (Nmc : gmo <> bcc) by exact (ne_sym lp _ _ _ _ S5 Hbcc ltac:(vm_compute; reflexivity)).
  assert (Lm : Mem.load Mint32 m gmo 0 = Some (Vptr pool (Ptrofs.repr (k2 * OW.OSZ)))).
  { apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact Lg ]. intros i _. split; [ exact Nmc | intros (E & _); exact (Npm E) ]. }
  pose proof (idle_run lp H12 pool go gmo (k * OW.OSZ) k2 ltac:(unfold OW.OSZ, OW.NSLOT in *; lia) Hk2 Hgo S5 Npg Npm m t m1 vres Hc Lm Hev) as Ch.
  assert (J : JM lp bm bc oc0 SafeB go pool bcc k st0 nb0 X0 k2 st m).
  { split; [ exact Hn0 | split; [ exact Hc | split; [ exact HV | exists g ] ] ].
    split; [ | exact (conj Hgn (conj U NV)) ]. split; [ exact HP | split; [ exact HVo | split; [ exact HX | ] ] ].
    intros la' rs' Sl R. rewrite S2 in Sl. injection Sl as <-. rewrite (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) in R. injection R as <-. exact Hin2'. }
  pose proof (chain_ghost lp H12 bm Hbm bc oc0 SafeB Hbc HS1 HS2 go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X0 (ex_intro _ st0 (conj eq_refl Hst0)) Xr Xs
                k2 Hk2 st (ex_intro _ st (conj eq_refl Hst)) HQ Hgen m m1 Ch J) as (Hn1 & Hc1 & HV1 & g1 & (HG1 & Hgn1 & U1 & NV1)).
  split; [ | exact HV1 ].
  intros l st' Hl Hin'. split; [ exact Hn1 | split; [ exact Hc1 | split; [ | split ] ] ].
  - intros Hp'. exfalso. destruct (ObjInv.P_back st l st' Hst Hl Hin' Hp') as (E & _). rewrite E, ObjInv.P_sp in Hgen. discriminate Hgen.
  - exact (ObjInv.hl_sp st0 pool (k * OW.OSZ) st st' m1 HQ Hgen).
  - exists g1. split; [ | exact (conj Hgn1 (conj U1 NV1)) ]. left. split; [ | exact (conj (proj1 HG1) (conj (proj1 (proj2 HG1)) (proj1 (proj2 (proj2 HG1))))) ].
    intros E. exfalso. pose proof (ObjInv.Qk_can st0 st HQ E) as Ec. rewrite Ec, ObjInv.P_sp in Hgen. discriminate Hgen.
Qed.
