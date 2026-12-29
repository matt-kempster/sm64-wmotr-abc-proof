(* MarioSpawn.v -- stage 4 of Mario's turn (docs/mario-turn-plan.md): one real run of spawn_particle, by the slot that runs bhvMario, keeps *)
(* NativeSpawn.JS (the script machine's state, and a ghost with all of Pobjc).  After its own flag store (NativeRun.put) the body is *)
(* spawn_object's body with gCurrentObject as the parent, so NativeSpawn.spawn_step does the rest. *)
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario area behavior_script object_helpers
  behavior_actions behavior_data spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjCreate ObjMake ObjOrigin ObjCopy PollKeep ClearKeep BhvStep
  ObjFamily ObjInv ObjRows ObjCensus ObjChild ObjDroplet SpawnOw SpawnNv SpawnPc FullPool UnloadObj AudioInv LsContract FfWorld UnloadRows SpawnRow StepFree FloorList.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs Require Import SpawnInit AGates NoAImpliesNoFlyLinked.
From SM64.Proofs.WMotRRequiresA Require NativeSpawn NativeBulk NativeRun PostKeep NvTab ObjStep EmaCall MarioCou ParticleBits RenderAnim.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Set Default Timeout 120.
Notation MARIOS := ObjWorld.MARIOS.

Lemma mar_12 : ~ In MARIOS ObjCensus.live12.
Proof. vm_compute. intros H. repeat (destruct H as [H | H]; [ discriminate H | ]). exact H. Qed.
(* the three rows whose scripts spawn water movers (ObjWorld.water_cut) are not in obj_w's list: his particle bits must not name them *)
Lemma kids : forallb (fun c => existsb (Pos.eqb c) ObjWorld.water_cut || NativeSpawn.kidc c) (map snd ParticleBits.TAB) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma kid_of : forall c, In c (map snd ParticleBits.TAB) -> existsb (Pos.eqb c) ObjWorld.water_cut = false -> NativeSpawn.kidc c = true.
Proof. intros c I N. pose proof (proj1 (forallb_forall _ _) kids c I) as Q. cbv beta in Q. rewrite N in Q. exact Q. Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
#[local] Existing Instance ClearKeep.pf_off.
Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables (go pool bcc : block) (kc : Z).
Hypothesis Hgo : Genv.find_symbol G SM64.Generated.behavior_script._gCurrentObject = Some go.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hbcc : Genv.find_symbol G SM64.Generated.behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Hkc : 0 <= kc < ObjWorld.NSLOT.
Notation oc := (kc * ObjWorld.OSZ).
Variables (st0 : vst) (nb0 : block) (st : vst).
Hypothesis Hst0' : exists s, s = st0 /\ In s vm_tab.
Hypothesis Hst' : exists s, s = st /\ In s vm_tab.
Hypothesis Em0 : v_s st0 = MARIOS.
Hypothesis Ems : v_s st = MARIOS.
Lemma sb_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
Proof. exact (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)). Qed.
Lemma sb_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
Proof. exact (SpawnRow.gs_safe lp SafeB Hsyms). Qed.
Lemma sb_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
Proof. exact (NvTab.gsv_safe lp SafeB Hsyms). Qed.

(* the ghost's extra fact: his slot is listed, and no surface names a free slot *)
Definition XM (g : mem) : Prop := EmaCall.XK lp Vundef pool kc g /\ StepFree.nr9 G g.
Lemma xm_s : SpawnRow.xsp lp bm bc oc0 SafeB pool kc XM.
Proof.
  intros g g1 k i HP HP1 T Hi Nk HR Sd F Hj (HX & N). split.
  - intros la rs Sl R. destruct (HR la Sl) as (rs2 & rs3 & R1 & Pop & _ & R2). rewrite R2 in R. injection R as <-. pose proof (HX la rs2 Sl R1) as I.
    apply NativeSpawn.in_upd; [ | intros J; apply in_or_app; left; exact J ]. destruct Pop as [-> | (l & E & ->)]; [ exact I | ].
    apply NativeSpawn.in_upd; [ exact I | ]. rewrite E. intros [J | J]; [ destruct (Nk J) | exact J ].
  - refine (proj1 (proj2 (ObjStep.xn_spawn lp bm bc oc0 SafeB (fun _ _ _ _ => True) _ pool Vundef kc Hp Hkc g g1 k i HP HP1 T Hi Nk HR Sd F Hj (conj I (conj N _))))).
    + repeat intro. exact Logic.I.
    + intros H. discriminate H.
Qed.
Lemma xm_t : forall g g1, Pobjc g -> Pobjc g1 ->
  (forall la, Genv.find_symbol G object_list_processor._gObjectListArray = Some la -> ObjWorld.rings g1 pool la = ObjWorld.rings g pool la) ->
  (forall j, ObjWorld.ld32 g1 pool (j * ObjWorld.OSZ + ObjWorld.O_CMD) = ObjWorld.ld32 g pool (j * ObjWorld.OSZ + ObjWorld.O_CMD)) ->
  ObjWorld.tsa G g1 = ObjWorld.tsa G g -> StepFree.sfr G g g1 -> XM g -> XM g1.
Proof.
  intros g g1 HP HP1 R C T F (HX & N). split; [ intros la rs Sl R1; apply (HX la rs Sl); rewrite <- (R la Sl); exact R1 | ].
  exact (StepFree.nr9_sfr G g g1 F (ObjStep.r9_same lp pool g g1 Hp R) N).
Qed.
Lemma xm_r : forall g la rs, XM g -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la -> ObjWorld.rings g pool la = Some rs -> In kc (concat rs)
  /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In kc (nth i rs [])).
Proof. intros g la rs (HX & _) Sl R. split; [ exact (HX la rs Sl R) | intros H; discriminate H ]. Qed.
Lemma n12 : ~ In (v_s st0) ObjCensus.live12. Proof. rewrite Em0. exact mar_12. Qed.
Lemma hvo : forall g g1, Mem.unchanged_on (fun b o => b = pool /\ oc + ObjWorld.O_CMD <= o < oc + ObjWorld.O_CMD + 40) g g1 -> BhvStep.Vo lp pool oc g st0 -> BhvStep.Vo lp pool oc g1 st0.
Proof. intros g g1 U. destruct Hst0' as (s & <- & I). exact (PostKeep.vo_un lp pool oc g g1 s (PollKeep.vm_depth s I) U). Qed.
Notation JS := (NativeSpawn.JS lp bm bc oc0 SafeB go pool bcc kc st0 nb0 XM st).
Notation NE := (NativeSpawn.NE lp).

(* spawn_object_at_origin leaves gCurrentObject *)
Lemma soao_cur : forall m pv mdl c bsc t m' vr, JS m -> Genv.find_symbol G c = Some bsc -> NativeSpawn.kidc c = true ->
  eval_funcall function_entry2 G m (Internal SM64.Generated.object_helpers.f_spawn_object_at_origin) [pv; Vint Int.zero; mdl; Vptr bsc Ptrofs.zero] t m' vr ->
  Mem.load Mint32 m' go 0 = Some (ObjWorld.slot_v pool kc) /\ exists k, vr = ObjWorld.slot_v pool k.
Proof.
  intros m pv mdl c bsc t m' vr HJ Hbsc Kid Hev. set (X := XM) in *.
    destruct (NativeSpawn.kidc_ok c Kid) as (w & Hw & W13 & W4 & W5 & W10 & Hch & _).
    pose proof HJ as (Hn & Hcu & HV & g & (HP & HVg & HX) & Hgn & Ug & NV).
    pose proof HP as ((_ & _ & HM) & (_ & _ & _ & _ & _ & _ & Hlvl) & _ & _ & _ &
      (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & Hl & Hf & Hgl & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp SM64.Generated.spawn_object.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    pose proof (SpawnRow.child_ok_cls c _ Hch) as Hcls.
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id x HP Hs)).
    assert (LB : forall id x ch z v, Genv.find_symbol G id = Some x -> Pos.eqb id SM64.Generated.behavior_script._gCurBhvCommand = false ->
              Pos.eqb id object_list_processor._gObjectPool = false -> Mem.load ch g x z = Some v -> Mem.load ch m x z = Some v).
    { intros id x ch z v Hs E1 E2 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Ug); [ | exact L ]. intros i _.
      split; [ exact (NE _ _ _ _ Hs Hbcc E1) | intros (E & _); exact (NE _ _ _ _ Hs Hp E2 E) ]. }
    (* the lists, at m *)
    assert (Rm : ObjWorld.rings m pool la = Some rs)
      by (rewrite (SpawnRow.t_rings lp pool bcc la kc Hp Hbcc Hl g m Ug VS); exact (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    assert (Fm : ObjWorld.free_list m pool fl = Some fs)
      by (rewrite (SpawnRow.t_free lp pool bcc fl kc Hp Hbcc Hf g m Ug VS); exact (ObjWorld.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C)).
    pose proof (proj1 (ObjWorld.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) as Nd.
    assert (Gm : ObjWorld.gfx_ok G pool m).
    { intros x Hx. destruct (ObjWorld.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C x Hx) as (H1 & H2). split.
      - intros j Hj. pose proof (H1 j Hj) as H0.
        rewrite !(SpawnRow.tslot lp pool bcc kc Hp Hbcc g m Ug VS) by (unfold ObjWorld.G_PAR, ObjWorld.G_PREV, ObjWorld.G_NEXT; cbn [size_chunk]; lia). exact H0.
      - rewrite !(SpawnRow.tsym lp pool bcc kc Hp Hbcc g m Ug VS _ _ Hx eq_refl). exact H2. }
    assert (Glm : Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero))
      by (apply (LB _ _ _ _ _ Hgl eq_refl eq_refl); exact (ObjWorld.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C)).
    (* the child script's first word *)
    assert (Hcv : In c (map BhvVM.v_s vm_tab)).
    { destruct Hcls as (_ & _ & (s & Is & Ew & _) & _). rewrite <- Ew. exact (in_map _ _ _ Is). }
    assert (Hcb : Pos.eqb c SM64.Generated.behavior_script._gCurBhvCommand = false /\ Pos.eqb c object_list_processor._gObjectPool = false).
    { assert (T : forallb (fun s => negb (Pos.eqb s SM64.Generated.behavior_script._gCurBhvCommand) && negb (Pos.eqb s object_list_processor._gObjectPool)) (map BhvVM.v_s vm_tab) = true)
        by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) T c Hcv) as E. apply andb_prop in E as [E1 E2].
      apply negb_true_iff in E1, E2. exact (conj E1 E2). }
    assert (Lw : Mem.load Mint32 m bsc (Ptrofs.unsigned Ptrofs.zero) = Some (Vint w)).
    { destruct (ObjWorld.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C c bsc 0%nat _ Hbsc Hcv Hw) as (v & L & Ev). cbn [ObjWorld.init_val] in Ev. subst v.
      exact (LB _ _ _ _ _ Hbsc (proj1 Hcb) (proj2 Hcb) L). }
    assert (Au : AudioInv.AudioInv G m).
    { intros b ch z b' o Hb' L. apply (proj1 (AudioInv.aud_w_eq G g) (FfWorld.lvl_w_aud G g Hlvl) b ch z b' o Hb'). rewrite <- L. symmetry.
      destruct Hb' as (id & Hid & Hs). apply (Mem.load_unchanged_on_1 _ _ _ ch b z Ug (VS id b Hs)).
      intros j _. split.
      + intros ->. assert (E : id = SM64.Generated.behavior_script._gCurBhvCommand) by exact (Genv.genv_vars_inj _ _ _ Hs Hbcc). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid.
      + intros (-> & _). assert (E : id = object_list_processor._gObjectPool) by exact (Genv.genv_vars_inj _ _ _ Hs Hp). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid. }
    pose proof (Ple_trans _ _ _ (mwf_real_nextbound lp bm bc oc0 SafeB g HM) (Ple_trans _ _ _ Hgn Hn)) as Hge.
  destruct (ObjOrigin.origin_real lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ _ bsc Ptrofs.zero w t m' vr
              Rm Fm Nd Gm Glm Lw (proj2 W13) W4 W5 W10 (fun _ => conj Au Hge) Hev) as (m1 & rs1 & k & fs1 & Tk & Hk & Ev & R1 & F1 & G1 & U & HF).
  pose proof (FullPool.took_unch lp pool la fl bpg m rs fs m1 rs1 k fs1 Tk) as U0.
  assert (Vg : Mem.valid_block m go) by exact (Plt_Ple_trans _ _ _ (VS _ _ Hgo) (Ple_trans _ _ _ Hgn Hn)).
  assert (N1 : go <> pool) by exact (NE _ _ _ _ Hgo Hp eq_refl). assert (N2 : go <> la) by exact (NE _ _ _ _ Hgo Hl eq_refl).
  assert (N3 : go <> fl) by exact (NE _ _ _ _ Hgo Hf eq_refl). assert (N4 : go <> bpg) by exact (NE _ _ _ _ Hgo Hb eq_refl).
  assert (K : forall z, ObjAlloc.AKEEP pool la fl bpg go z /\ ObjCreate.KP pool (k * ObjWorld.OSZ) go z).
  { intros z. split; [ split | left; exact N1 ]; [ intros [(E & _) | (E & _)]; [ exact (N1 E) | exact (N4 E) ] | intros [(E & _) | [E | E]]; [ exact (N1 E) | exact (N2 E) | exact (N3 E) ] ]. }
  split; [ | exists k; exact Ev ].
  apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ intros i _; exact (K i) | ].
  apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U0); [ | exact Hcu ]. intros i _. destruct (K i) as (A & B).
  exact (conj A (conj B (UnloadObj.gblk_not G UnloadObj.ws_u _ go Hgo ltac:(vm_compute; reflexivity)))).
Qed.

(* his own store into raw word 22 *)
Lemma flag_js : forall m v m1, JS m -> NativeBulk.nptr Mint32 v -> Mem.store Mint32 m pool (oc + 224) v = Some m1 -> JS m1.
Proof.
  intros m v m1 (Hn & Hcu & HV & g & (HP & HVg & HX) & Hgn & Ug & NV) Nv S.
  assert (Vp : Mem.valid_block g pool) by exact (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ HP Hp).
  destruct (ObjRows.gr_store _ _ g m _ _ _ _ m1 Ug NV Vp S) as (g1 & Sg & U1 & NV1).
  destruct (NativeRun.flag_pc lp bm Hbm bc oc0 SafeB Hbc pool Hp g v kc g1 HP Hkc Nv Sg) as (HP1 & Rng & Cmd & Tsa & Sfr).
  destruct Hst0' as (s0' & E0' & I0). subst s0'. destruct Hst' as (s1' & E1' & I1). subst s1'.
  assert (Lb : forall ch b z, b <> pool -> Mem.load ch m1 b z = Mem.load ch m b z) by (intros ch b z N; apply (Mem.load_store_other _ _ _ _ _ _ S); left; exact N).
  assert (Lp : forall z, oc + 228 <= z -> Mem.load Mint32 m1 pool z = Mem.load Mint32 m pool z) by (intros z D; apply (Mem.load_store_other _ _ _ _ _ _ S); right; right; cbn [size_chunk]; lia).
  split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact Hn | split; [ | split ] ].
  - unfold BhvStep.cur in *. rewrite Lb; [ exact Hcu | exact (NE _ _ _ _ Hgo Hp eq_refl) ].
  - destruct HV as ((bb & Hbb & L) & L2 & K). split; [ | split ].
    + exists bb. split; [ exact Hbb | ]. rewrite Lb; [ exact L | exact (NE _ _ _ _ Hbcc Hp eq_refl) ].
    + rewrite Lp by (unfold ObjWorld.O_SIDX; lia). exact L2.
    + intros n f Hf. pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite Hf; discriminate)) as D1.
      rewrite Lp by (unfold ObjWorld.O_STK; lia). exact (K n f Hf).
  - exists g1. split; [ | split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg); exact Hgn | exact (conj U1 NV1) ] ].
    split; [ exact HP1 | split; [ | exact (xm_t g g1 HP HP1 Rng Cmd Tsa Sfr HX) ] ].
    apply (PostKeep.vo_un lp pool oc g g1 st0 (PollKeep.vm_depth st0 I0)); [ | exact HVg ].
    apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi (_ & H). cbn [size_chunk] in Hi. unfold ObjWorld.O_CMD in H. lia.
Qed.
(* the two calls are spawn_object's body *)
Lemma so_build : forall m po mdl bsc t1 m1 ko t2 m2 v2,
  eval_funcall function_entry2 G m (Internal SM64.Generated.object_helpers.f_spawn_object_at_origin) [Vptr pool po; Vint Int.zero; Vint mdl; Vptr bsc Ptrofs.zero] t1 m1 (Vptr pool ko) ->
  eval_funcall function_entry2 G m1 (Internal SM64.Generated.object_helpers.f_obj_copy_pos_and_angle) [Vptr pool ko; Vptr pool po] t2 m2 v2 ->
  eval_funcall function_entry2 G m (Internal SM64.Generated.object_helpers.f_spawn_object) [Vptr pool po; Vint mdl; Vptr bsc Ptrofs.zero] (t1 ** t2 ** E0) m2 (Vptr pool ko).
Proof.
  intros m po mdl bsc t1 m1 ko t2 m2 v2 X1 X2.
  destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_soo) as (b1 & S1 & R1).
  destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_cpa) as (b2 & S2 & R2).
  eapply eval_funcall_internal with (e := empty_env) (m1 := m) (m3 := m2).
  - constructor.
    + constructor.
    + cbn. repeat constructor; cbn; intuition discriminate.
    + intros x y I1 I2 E. subst y. cbn in I1, I2. repeat (destruct I1 as [<- | I1]; [ repeat (destruct I2 as [I2 | I2]; [ discriminate I2 | ]); destruct I2 | ]). destruct I1.
    + constructor.
    + reflexivity.
  - cbn [fn_body SM64.Generated.object_helpers.f_spawn_object]. eapply exec_Sseq_1.
    + rewrite <- (E0_right t1). eapply exec_Sseq_1.
      * eapply exec_Scall; [ reflexivity | eapply eval_Elvalue; [ apply eval_Evar_global; [ apply PTree.gempty | exact S1 ] | apply deref_loc_reference; reflexivity ]
          | | exact R1 | reflexivity | exact X1 ].
        repeat (econstructor; try reflexivity).
      * econstructor. apply eval_Etempvar. reflexivity.
    + eapply exec_Sseq_1.
      * eapply exec_Scall; [ reflexivity | eapply eval_Elvalue; [ apply eval_Evar_global; [ apply PTree.gempty | exact S2 ] | apply deref_loc_reference; reflexivity ]
          | | exact R2 | reflexivity | exact X2 ].
        repeat (econstructor; try reflexivity).
      * econstructor. apply eval_Etempvar. reflexivity.
  - split; [ discriminate | reflexivity ].
  - reflexivity.
Qed.
(* one spawn_particle; the script is one whose child obj_w may hold *)
Theorem part_js : forall m a mdl c bsc t m' vr, JS m -> Genv.find_symbol G c = Some bsc -> NativeSpawn.kidc c = true ->
  eval_funcall function_entry2 G m (Internal object_list_processor.f_spawn_particle) [a; Vint mdl; Vptr bsc Ptrofs.zero] t m' vr -> JS m'.
Proof.
  intros m a mdl c bsc t m' vr HJ Hbsc Kid H. pose proof (LidReal.Hcs lp H12) as Hcenv.
  pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_soo) as F1.
  pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_cpa) as F2.
  assert (Hgo' : Genv.find_symbol G object_list_processor._gCurrentObject = Some go) by exact Hgo.
  assert (Cur : Mem.load Mptr m go 0 = Some (Vptr pool (Ptrofs.repr oc))) by exact (proj1 (proj2 HJ)). assert (Rk : 0 <= oc <= 145312) by (unfold ObjWorld.NSLOT, ObjWorld.OSZ in *; lia).
  fstart object_list_processor.f_spawn_particle.
  stp; stp; gl; ldk; evs; stp; stp; intros old Lo; ofs Lo; evs; stp; destruct a as [| ia | | | |]; destruct old as [| io | | | |]; evs; intros v Ev; try discriminate Ev.
  assert (Ev' : v = Vint (Int.and io ia)) by (injection Ev as <-; reflexivity). subst v. clear Ev. intros v Ev.
  change (Some (Val.of_bool (negb (negb (Int.eq (Int.and io ia) Int.zero)))) = Some v) in Ev. rewrite negb_involutive in Ev. injection Ev as <-.
  destruct (Int.eq (Int.and io ia) Int.zero); cbn [Val.of_bool]; [ change Vtrue with (Vint Int.one) | change Vfalse with (Vint Int.zero) ]; evs.
  2: { stp. unfold Post; evs. exact HJ. }
  do 3 stp; gl; ldk; evs. do 2 stp; gl; ldk; evs. do 2 stp; intros old2 Lo2; ofs Lo2; evs.
  stp. destruct old2 as [| io2 | | | |]; (split; [ reflexivity | ]); evs; try (intros v Ev; discriminate Ev). 
  intros vo Eo. assert (Eo' : vo = Vint (Int.or io2 ia)) by (injection Eo as <-; reflexivity). subst vo. clear Eo. evs. intros vo Eo.
  assert (Eo' : vo = Vint (Int.or io2 ia)) by (injection Eo as <-; reflexivity). subst vo. clear Eo. intros m1 S. ofs S. replace (oc + 136 + 0 + 4 * 22) with (oc + 224) in S by lia.
  assert (HJ1 : JS m1) by (refine (flag_js m _ m1 HJ _ S); intros P; apply SpawnNv.cvok_np; intros b0 o0 X; discriminate X).
  assert (Cur1 : Mem.load Mptr m1 go 0 = Some (Vptr pool (Ptrofs.repr oc))) by exact (proj1 (proj2 HJ1)).
  do 4 stp; gl; ldk; evs. stp. callee F1 m2 E1. evs.
  destruct (soao_cur m1 _ _ c bsc _ m2 _ HJ1 Hbsc Kid E1) as (Cur2 & k & Ek). subst vr0. unfold ObjWorld.slot_v in E1, Cur2 |- *.
  change (Mem.load Mptr m2 go 0 = Some (Vptr pool (Ptrofs.repr oc))) in Cur2.
  stp. do 2 stp; gl; ldk; evs. stp. callee F2 m3 E2. evs. unfold Post; evs.
  exact (proj1 (NativeSpawn.spawn_step lp H12 bm Hbm bc oc0 SafeB Hbc sb_scr sb_gs go pool bcc kc Hgo Hp Hbcc Hkc st0 nb0 XM st Hst' xm_s
    (fun g la rs X Sl R => proj1 (xm_r g la rs X Sl R)) hvo n12 (fun g X => proj2 X) m1 kc mdl c bsc _ m3 _ HJ1 Hkc Hbsc Kid (so_build _ _ _ _ _ _ _ _ _ _ E1 E2))).
Qed.
End S.
