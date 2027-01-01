(* ======================================================================= *)
(* OrientLeaf.v -- obj_orient_graph(o, ..) keeps SpawnWalk.WInv and WRel:   *)
(* it writes the slot's throwMatrix, gGfxPoolEnd and the pool that points   *)
(* into (OrientFoot.orient_run), and the end pointer stays in the pool      *)
(* (GFP).  ori_w is the walk's leaf for object_step's callers.              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require object_helpers object_list_processor area behavior_data memory buffers obj_behaviors math_util surface_load level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs Require MtxfBody.
From SM64.Proofs.WMotRRequiresA Require Import SurfXf.
From SM64.Proofs.WMotRRequiresA Require ObjAlloc WpKit.
From SM64.Proofs.WMotRRequiresA Require CeilList TerrainSound SurfLeaves SurfVerts RenderAnim.
From SM64.Proofs.MarioModel Require MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require OrientFoot LidReal LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls.
(* called with no pointer (an odd first argument) it returns at once or gets stuck *)
Module NUL.
Import ListNotations.
Local Open Scope Z_scope.
Import MarioModel.MathGeomGated CeilList TerrainSound WpKit SurfLeaves SurfXf SurfVerts LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls OrientFoot.
Section N.
Ltac uP := match goal with P := retQ _ _ |- _ => unfold P end; evs.
Variable ge : genv.
Lemma wp_sete : forall e x a (Q : post) L m, (forall le v, agree L le -> eval_expr ge e le m a v -> Q Out_normal (up x v L) m) -> wp ge e (Sset x a) Q L m.
Proof. intros e x a Q L m H le t le' m' out A X. inv X. eexists. split; [ apply agree_up; exact A | eapply H; eassumption ]. Qed.
Theorem null_run : forall m v1 nx ny nz t m' vr, (forall b o, v1 <> Vptr b o) ->
  eval_funcall function_entry2 ge m (Internal obj_behaviors.f_obj_orient_graph) [v1; nx; ny; nz] t m' vr -> fr (fun _ _ => False) m m'.
Proof.
  intros m v1 nx ny nz t m' vr NP H. fstartv obj_behaviors.f_obj_orient_graph.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ =>
    rename b1 into x1; rename b2 into x2; rename A1 into Al1; rename A2 into Al2; rename M2 into mA; rename M1 into ma1 end.
  assert (S0 : fr (fun _ _ => False) m mA) by (eapply fr_trans; eapply fr_alloc; eassumption).
  assert (N1 : ~ Mem.valid_block m x1) by exact (Mem.fresh_block_alloc _ _ _ _ _ Al1).
  assert (N2 : ~ Mem.valid_block m x2) by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ Al2 (Mem.valid_block_alloc _ _ _ _ _ Al1 _ V))).
  clear Al1 Al2.
  stp. stp. apply wp_seta. intros v8. evs. apply if_any.
  { stp. uP. intros mf Hf. apply fr_frees in Hf. cbn [map fst In] in Hf. apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact S0 ]; intros ? ? _ [] | ].
    eapply fr_impl; [ | exact Hf ]. intros bb i _ [<- | [<- | []]]; right; assumption. }
  stp. stp. stp. apply wp_sete. intros le v A E. exfalso.
  assert (Lo : le ! obj_behaviors._obj = Some v1) by (apply A; cbn [fnd up]; clo; reflexivity).
  repeat match goal with
    | X : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv X
    | X : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv X
    | X : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv X
    | X : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv X
    | X : eval_expr _ _ _ _ (Etempvar _ _) (Vptr ?b ?o) |- _ => apply RenderAnim.ev_temp in X; rewrite Lo in X; injection X as X; exact (NP b o X) end.
Qed.
End N.
End NUL.
From SM64.Proofs.WMotRRequiresA Require Import ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require Import LinkWalk.
From SM64.Proofs.WMotRRequiresA Require Import SpawnWalk.
From SM64.Proofs.WMotRRequiresA Require ListRel.
Import ListNotations.
Local Open Scope Z_scope.
Definition ORI : ident := obj_behaviors._obj_orient_graph.
Lemma dm_ori : (prog_defmap obj_behaviors.prog) ! ORI = Some (Gfun (Internal obj_behaviors.f_obj_orient_graph)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_adl : (prog_defmap memory.prog) ! memory._alloc_display_list = Some (Gfun (Internal memory.f_alloc_display_list)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_atn : (prog_defmap math_util.prog) ! math_util._mtxf_align_terrain_normal = Some (Gfun (Internal math_util.f_mtxf_align_terrain_normal)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_v3 : (prog_defmap math_util.prog) ! math_util._vec3f_set = Some (Gfun (Internal math_util.f_vec3f_set))
  /\ (prog_defmap math_util.prog) ! math_util._vec3f_normalize = Some (Gfun (Internal math_util.f_vec3f_normalize))
  /\ (prog_defmap math_util.prog) ! math_util._vec3f_cross = Some (Gfun (Internal math_util.f_vec3f_cross)).
Proof. repeat split; vm_compute; reflexivity. Qed.
Section OL.
  Context {PK : PKeep} {SK : SKeep}.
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
  Variable Q : Z -> Prop.
  Variables R9 R4 : list Z.
  Hypothesis HQ : ~ Q k0.
  Notation WI := (WInv lp pool gB la fl gol k0 nb0 Q R9 R4).
  Notation WR := (WRel lp pool k0 nb0 Q []).
  Notation oo := (k0 * OW.OSZ).
  Lemma rsv : forall q id f, Linking.linkorder q lp -> (prog_defmap q) ! id = Some (Gfun (Internal f)) -> MathGeomGated.resolves_to G id f.
  Proof.
    intros q id f L D b fd S F. refine (LidReal.is_fn_of lp q id f L D b fd S _). cbn [Genv.find_funct]. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [ exact F | congruence ].
  Qed.
  Lemma ori_keep : forall bpe bg m m', WI m -> Genv.find_symbol G memory._gGfxPoolEnd = Some bpe -> Genv.find_symbol G buffers._gGfxPools = Some bg ->
    fr (fun b i => (b = bg \/ b = bpe) \/ (b = pool /\ oo + 80 <= i < oo + 84)) m m' -> (exists o', Mem.load Mint32 m' bpe 0 = Some (Vptr bg o')) -> WI m' /\ WR m m'.
  Proof.
    intros bpe bg m m' H Se Sg (_ & U0) KE. pose proof (w_nb _ _ _ _ _ _ _ _ _ _ _ m H) as N. pose proof (j_l _ _ _ _ _ _ _ _ _ _ _ m H) as HL.
    assert (NG : forall g b, Genv.find_symbol G g = Some b -> Pos.eqb g memory._gGfxPoolEnd = false -> Pos.eqb g buffers._gGfxPools = false -> b <> bg /\ b <> bpe)
      by (intros g b S E1 E2; split; [ exact (ne_g lp _ _ _ _ S Sg E2) | exact (ne_g lp _ _ _ _ S Se E1) ]).
    pose proof (NG _ _ Hp eq_refl eq_refl) as (P1 & P2). pose proof (NG _ _ Hl eq_refl eq_refl) as (A1 & A2).
    assert (U : forall P : block -> Z -> Prop, (forall z, ~ P bg z) -> (forall z, ~ P bpe z) -> (forall z, oo + 80 <= z < oo + 84 -> ~ P pool z) -> Mem.unchanged_on P m m').
    { intros P X1 X2 X3. refine (Mem.unchanged_on_implies _ _ _ _ U0 _). intros b z Hz V. split; [ exact V | ]. intros [[-> | ->] | (-> & D)]; [ exact (X1 z Hz) | exact (X2 z Hz) | exact (X3 z D Hz) ]. }
    assert (Kr : 0 <= k0 < 240) by exact Hk0.
    assert (Lp : forall ch j d v, (j <> k0 \/ d + size_chunk ch <= 80 \/ 84 <= d) -> 0 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m pool (j * OW.OSZ + d) = Some v -> Mem.load ch m' pool (j * OW.OSZ + d) = Some v).
    { intros ch j d v D D0 D1 L. refine (Mem.load_unchanged_on (fun b z => b = pool /\ ~ oo + 80 <= z < oo + 84) _ _ _ _ _ _ (U _ _ _ _) _ L).
      - intros z (E & _). exact (P1 (eq_sym E)).
      - intros z (E & _). exact (P2 (eq_sym E)).
      - intros z Hz (_ & X). exact (X Hz).
      - intros z Hz. split; [ reflexivity | ]. change OW.OSZ with 608 in *. lia. }
    assert (Lv : forall ch d, d + size_chunk ch <= 80 \/ 84 <= d -> 0 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m' pool (oo + d) = Mem.load ch m pool (oo + d)).
    { intros ch d D D0 D1. refine (Mem.load_unchanged_on_1 (fun b z => b = pool /\ ~ oo + 80 <= z < oo + 84) _ _ _ _ _ (U _ _ _ _) (g_valid lp nb0 Hnb0 _ _ _ N Hp) _).
      - intros z (E & _). exact (P1 (eq_sym E)).
      - intros z (E & _). exact (P2 (eq_sym E)).
      - intros z Hz (_ & X). exact (X Hz).
      - intros z Hz. split; [ reflexivity | lia ]. }
    assert (I' : LInv lp pool gB la fl gol k0 nb0 m').
    { apply (dvm_inv lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 m m' HL). apply U.
      - intros z (_ & V). apply V. left. exists buffers._gGfxPools. split; [ vm_compute; reflexivity | exact Sg ].
      - intros z (_ & V). apply V. left. exists memory._gGfxPoolEnd. split; [ vm_compute; reflexivity | exact Se ].
      - intros z Hz ([(X & _) | (_ & X)] & _); [ exact (pool_PB lp pool gB Hp HgB nb0 X) | ].
        refine (lk_off k0 80 4 z Hk0 _ _ _ _ X); [ lia | change OW.OSZ with 608; lia | vm_compute; reflexivity | lia ]. }
    assert (R' : LRel0 lp pool k0 nb0 m m').
    { apply U.
      - intros z (_ & X & _). apply X. right. exists buffers._gGfxPools. split; [ right; left; reflexivity | exact Sg ].
      - intros z (_ & X & _). apply X. right. exists memory._gGfxPoolEnd. split; [ left; reflexivity | exact Se ].
      - intros z Hz ([K | (_ & r & Ir & Hr)] & _ & _); [ exact (gk_ne lp nb0 _ _ K POOL eq_refl eq_refl Hp) | ]. change OW.OSZ with 608 in *. cbn [RSL In] in Ir.
        repeat (destruct Ir as [<- | Ir]; [ cbn [fst snd] in Hr; lia | ]). destruct Ir. }
    assert (KP : PSL pool k0 m').
    { intros b o L. apply (proj1 (j_o _ _ _ _ _ _ _ _ _ _ _ m H)). rewrite <- L. symmetry. apply Lv; cbn [size_chunk]; lia. }
    assert (KG : GFP lp m').
    { intros b1 b2 S1 S2. rewrite Se in S1. rewrite Sg in S2. injection S1 as <-. injection S2 as <-. exact KE. }
    set (RC := fun b z => b = la \/ b = pool /\ exists j, 0 <= j < OW.NSLOT /\ j * OW.OSZ + 96 <= z < j * OW.OSZ + 104).
    assert (URC : Mem.unchanged_on RC m m').
    { apply U.
      - intros z [E | (E & _)]; congruence.
      - intros z [E | (E & _)]; congruence.
      - intros z Hz [E | (_ & j & Hj & Hr)]; [ exact (ne_g lp _ _ _ _ Hp Hl eq_refl E) | change OW.OSZ with 608 in *; lia ]. }
    assert (KR : forall rs, OW.rings m pool la = Some rs -> OW.rings m' pool la = Some rs).
    { intros rs L1. refine (ObjAlloc.rings_keep pool la RC _ _ _ m' _ (ne_g lp _ _ _ _ Hp Hl eq_refl) URC L1).
      - intros j i Hj Hi. unfold OW.O_NEXT, OW.O_PREV in Hi. right. split; [ reflexivity | exists j; split; [ exact Hj | lia ] ].
      - intros i. left. reflexivity. }
    assert (KB : OW.bhv_at G pool m' k0).
    { apply (OW.bhv_at_eq G pool m m' k0); [ | exact (proj2 (proj2 (j_o _ _ _ _ _ _ _ _ _ _ _ m H))) ]. apply Lv; unfold OW.O_BHV; cbn [size_chunk]; lia. }
    assert (KL : ListRel.LSR G k0 m m').
    { apply (ListRel.lsr_keep G k0 pool la Hp Hl m m' KR (ls_glob lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R')).
      - intros k v Hk _ L. apply (Lp Mint32 k OW.O_CMD v); unfold OW.O_CMD; cbn [size_chunk]; [ lia .. | exact L ].
      - intros k v Hk _ _ L. apply (Lp Mint16signed k OW.O_FLAGS v); unfold OW.O_FLAGS; cbn [size_chunk]; [ lia .. | exact L ]. }
    assert (KS : forall j d, (exists L, SK = Some L) -> 0 <= j < OW.NSLOT -> d = 16 \/ d = 20 -> Mem.load Mint32 m' pool (j * OW.OSZ + d) = Mem.load Mint32 m pool (j * OW.OSZ + d)).
    { intros j d (L & E) Hj D. destruct (j_s _ _ _ _ _ _ _ _ _ _ _ m H L E) as (_ & Cz & Nz).
      assert (X : exists v, Mem.load Mint32 m pool (j * OW.OSZ + d) = Some v) by (destruct D as [-> | ->]; [ eexists; exact (Cz j Hj) | destruct (Nz j Hj) as (v & Lx & _); exists v; exact Lx ]).
      destruct X as (v & Lx). rewrite Lx. apply Lp; cbn [size_chunk]; [ lia .. | exact Lx ]. }
    split; [ | split; [ exact R' | split ] ].
    - constructor; [ exact I' | | exact (j9_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R') | exact (opt_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R' KP KB) | exact (pin_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R' KG) | exact (nw_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R') | exact (ListRel.lsr_r6 _ _ _ _ _ KL (j_c _ _ _ _ _ _ _ _ _ _ _ m H)) | exact (skp_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R' KS) ].
      destruct (i_ls _ _ _ _ _ _ _ _ _ HL) as (rs & fs & L1 & _). intros rs' L1'. rewrite (KR rs L1) in L1'. injection L1' as <-. exact (j_r _ _ _ _ _ _ _ _ _ _ _ m H rs L1).
    - apply U.
      + intros z (E & _). congruence.
      + intros z (E & _). congruence.
      + intros z Hz (_ & [(j & d & Qj & Hj & D & E) | (r & [] & _)]). unfold Dq in D. change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *.
        assert (j = k0) by lia. subst j. exact (HQ Qj).
    - exact KL.
  Qed.
  Theorem ori_w : forall b fd, Genv.find_symbol G ORI = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    w_sem lp pool gB la fl gol k0 nb0 Q [] R9 R4 fd [AK KSelf; any; any; any] false.
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev Hva H. pose proof (linked12_LO_math lp H12) as LM. pose proof dm_v3 as (D1 & D2 & D3).
    rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_ori _ _ Hs Hff) in Hev. clear Hs Hff.
    inversion Hva as [| k1 v1 ks1 vs1 A1 F1 E1 E1']; subst. inversion F1 as [| k2 v2 ks2 vs2 _ F2 E2 E2']; subst. inversion F2 as [| k3 v3 ks3 vs3 _ F3 E3 E3']; subst.
    inversion F3 as [| k4 v4 ks4 vs4 _ F4 E4 E4']; subst. inversion F4; subst. clear Hva F1 F2 F3 F4. cbn [akw] in A1.
    destruct (SymbolicLinking.linkorder_resolves_symbol lp memory.prog memory._gGfxPoolEnd _ (linked12_LO_memory lp H12) ltac:(vm_compute; reflexivity)) as (bpe & Se).
    destruct (SymbolicLinking.linkorder_resolves_symbol lp buffers.prog buffers._gGfxPools _ (linked12_LO_buffers lp H12) ltac:(vm_compute; reflexivity)) as (bg & Sg).
    destruct (proj2 (proj2 (j_m _ _ _ _ _ _ _ _ _ _ _ m H)) bpe bg Se Sg) as (o & Lo). pose proof (w_nb _ _ _ _ _ _ _ _ _ _ _ m H) as N.
    assert (Dv : (exists b1 o1, v1 = Vptr b1 o1) \/ forall b1 o1, v1 <> Vptr b1 o1) by (destruct v1; [ right; discriminate .. | left; eauto ]).
    destruct Dv as [(b1 & o1 & ->) | Np].
    2:{ pose proof (NUL.null_run G m v1 v2 v3 v4 t m' vres Np Hev) as F. destruct (ori_keep bpe bg m m' H Se Sg) as (A & B); [ | | split; [ exact A | split; [ exact B | discriminate ] ] ].
      - exact (fr_impl _ _ _ _ (fun _ _ _ (X : False) => match X with end) F).
      - exists o. exact (fr_keep _ _ _ _ _ _ _ F Lo (fun _ _ X => X)). }
    destruct (A1 _ _ eq_refl) as (-> & ->).
    assert (Sq : forall va m0 v m1, WpKit.calls G OrientFoot.MU._sqrtf va m0 v m1 -> m1 = m0)
      by (intros va m0 v m1 (b1 & fd1 & t1 & S1 & F1 & Ev); exact (MtxfBody.sqrtf_memid lp H12 Hsq b1 fd1 m0 va t1 m1 v S1 F1 Ev)).
    destruct (OrientFoot.orient_run G (ObjAlloc.cenv_of lp _ (linked12_LO_surface_load lp H12)) Sq (conj (rsv _ _ _ LM D1) (conj (rsv _ _ _ LM D2) (rsv _ _ _ LM D3)))
      (rsv _ _ _ (linked12_LO_memory lp H12) dm_adl) (rsv _ _ _ LM dm_atn) m pool oo bpe bg o v2 v3 v4 t m' vres) as (F & KE).
    - change OW.OSZ with 608. change OW.NSLOT with 240 in Hk0. lia.
    - change OW.OSZ with 608. change OW.NSLOT with 240 in Hk0. lia.
    - exact Se.
    - exact Lo.
    - exact (g_valid lp nb0 Hnb0 _ _ _ N Sg).
    - exact (g_valid lp nb0 Hnb0 _ _ _ N Hp).
    - exact (ne_g lp _ _ _ _ Sg Se eq_refl).
    - exact (ne_g lp _ _ _ _ Hp Se eq_refl).
    - exact Hev.
    - destruct (ori_keep bpe bg m m' H Se Sg F KE) as (A & B). split; [ exact A | split; [ exact B | discriminate ] ].
  Qed.
End OL.
