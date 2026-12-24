(* ====================================================================== *)
(* SpawnPc.v -- a spawn keeps the objects step's memory invariant         *)
(* (GOAL 2 objects, 2026-12-24).                                          *)
(*                                                                        *)
(* spawn_pobjc: g satisfies ClearKeep.Pobjc; g1 is g after a spawn AND    *)
(* whatever the spawn site then stores into the child: slot k moved from  *)
(* the free list to ring i, every other changed byte in slot k or in a    *)
(* listed global (ws, checked against the ids the invariant reads:        *)
(* ws_ok).  Then g1 satisfies Pobjc.  Asked of the child at the END:      *)
(*   - SpawnOw.spawned: script and behavior = the child's, no floor type, *)
(*     no collisions, parentObj a slot, interactType a WMotR one other    *)
(*     than POLE / CANNON_BASE;                                           *)
(*   - angular velocity zero, unless the slot is not gMarioPlatform;      *)
(*   - SpawnOw.child_cls: the script is live, unpinned, its ring neither  *)
(*     9 nor 11 (child_ok computes it; spawn_children lists them).        *)
(* Asked of the entry: SpawnOw.fresh_ok, nothing still names slot k.      *)
(* Position, angle, scale, velocity, hitbox, behaviour params are free.   *)
(* Users: the script commands SPAWN_CHILD / SPAWN_WATER_DROPLET           *)
(* (SpawnRow); the natives' spawn_object calls next.                      *)
(* ====================================================================== *)

From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario
  area behavior_script interaction platform_displacement.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.PermWalk Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjCreate PollKeep PlatformKeep BhvVM
  ClearKeep BhvStep SpawnOw.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.

(* ---- the written globals: apart from every id the invariant reads ---- *)
Definition links3 : list ident :=
  [OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode].
(* the ids of mem_ok's rows, the platform, the pool *)
Definition misc_ids : list ident :=
  [OLP._gObjectPool; level_update._gMarioStates; mario._gControllers; mario._gMarioState;
   interaction._gGlobalTimer; interaction._sInteractionHandlers; mario._gMarioAnimsBuf;
   platform_displacement._gMarioPlatform] ++ knockback_table_ids.
Definition notin (l : list ident) (g : ident) : bool := negb (existsb (Pos.eqb g) l).
Definition ws_ok (ws : list ident) : bool :=
  forallb (fun g => notin core_ids g && notin lvl_rd_ids g && notin misc_ids g && notin PollKeep.ow_ids g
                    && notin (map BhvVM.v_s BhvVM.vm_tab) g) ws.
(* the two script handlers' globals: the script cursor, the random seed *)
Lemma ws2_ok : ws_ok [behavior_script._gCurBhvCommand; behavior_script._gRandomSeed16] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma links_ok : forallb (fun g => notin core_ids g && notin lvl_rd_ids g && notin misc_ids g
                    && notin (map BhvVM.v_s BhvVM.vm_tab) g) links3 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma notin_ne : forall l g, notin l g = true -> forall x, In x l -> x <> g.
Proof.
  intros l g H x Hx ->. unfold notin in H. apply negb_true_iff in H.
  assert (E : existsb (Pos.eqb g) l = true) by (apply existsb_exists; exists g; split; [ exact Hx | apply Pos.eqb_refl ]).
  congruence.
Qed.

Section PC.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Notation MWF := (MWF_real lp bm bc oc0 SafeB).
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Notation u := Ptrofs.unsigned.

  Variables (pool la fl bpg : block).
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.

  Variable ws : list ident.
  Hypothesis Hws : ws_ok ws = true.
  Notation xs := (links3 ++ ws).

  Variables (g g1 : mem) (rs : list (list Z)) (k : Z) (fs : list Z) (i : nat) (c : ident) (bsc : block).
  Hypothesis HP : Pobjc g.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.
  Hypothesis PB : BhvStep.pback g g1.
  Hypothesis U : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z
                   /\ ObjCreate.KP pool (k * OW.OSZ) b z /\ ~ rgb lp ws b) g g1.
  Hypothesis CL : forall gp, closed_by gp g -> gp pool <> None ->
    (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' g1.
  Hypothesis R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr g1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b'.
  Hypothesis Hr : OW.rings g pool la = Some rs.
  Hypothesis Hfr : OW.free_list g pool fl = Some (k :: fs).
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Hypothesis Hi : (i < OW.NLIST)%nat.
  Hypothesis Hc : SpawnOw.child_cls c i.
  Hypothesis Hbsc : Genv.find_symbol G c = Some bsc.
  Hypothesis Hfresh : SpawnOw.fresh_ok G pool bm g rs k.
  Hypothesis Hr1 : OW.rings g1 pool la = Some (ObjRing.upd rs i (nth i rs [] ++ [k])).
  Hypothesis Hf1 : OW.free_list g1 pool fl = Some fs.
  Hypothesis Hg1 : OW.gfx_ok G pool g1.
  Hypothesis Hsp : SpawnOw.spawned pool g1 k bsc.
  Hypothesis Hav : (forall a, In a OW.ANGV -> Mem.load Mint32 g1 pool (k * OW.OSZ + (136 + 4 * a)) = Some (Vint Int.zero))
    \/ (forall bp, Genv.find_symbol G platform_displacement._gMarioPlatform = Some bp ->
          Mem.load Mint32 g bp 0 <> Some (OW.slot_v pool k)).

  Lemma SNE : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    id1 <> id2 -> b1 <> b2.
  Proof. intros id1 id2 b1 b2 H1 H2 Ne ->. apply Ne. eapply Genv.genv_vars_inj; eassumption. Qed.
  Lemma Hpl : pool <> la. Proof. apply (SNE _ _ _ _ Hp Hl); vm_compute; discriminate. Qed.
  Lemma Hpf : pool <> fl. Proof. apply (SNE _ _ _ _ Hp Hf); vm_compute; discriminate. Qed.
  Lemma Hpb : pool <> bpg. Proof. apply (SNE _ _ _ _ Hp Hb); vm_compute; discriminate. Qed.

  (* a block off the pool and the written globals keeps every load *)
  Lemma ld_u : forall ch b z, (forall z', z <= z' < z + size_chunk ch ->
      ObjAlloc.AKEEP pool la fl bpg b z' /\ ObjCreate.KP pool (k * OW.OSZ) b z' /\ ~ rgb lp ws b) ->
    Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros ch b z Hz. destruct (plt b (Mem.nextblock g)) as [V | V].
    - exact (Mem.load_unchanged_on_1 _ g g1 ch b z U V Hz).
    - assert (A : forall m, Mem.nextblock m = Mem.nextblock g -> Mem.load ch m b z = None).
      { intros m E. destruct (Mem.load ch m b z) eqn:L; [ exfalso | reflexivity ]. apply V. rewrite <- E.
        apply (Mem.valid_access_valid_block m ch b z).
        apply (Mem.valid_access_implies _ _ _ _ Readable); [ exact (Mem.load_valid_access _ _ _ _ _ L) | constructor ]. }
      rewrite (A g1 NB), (A g eq_refl). reflexivity.
  Qed.
  Lemma LG : forall b, b <> pool -> ~ rgb lp xs b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros b N1 N2 ch z. apply ld_u. intros z' _.
    assert (Nr : forall id x, In id links3 -> Genv.find_symbol G id = Some x -> b <> x).
    { intros id x Hin Hs ->. apply N2. exists id. split; [ apply in_or_app; left; exact Hin | exact Hs ]. }
    assert (Bl : b <> la) by (apply (Nr OLP._gObjectListArray); [ cbn; auto | exact Hl ]).
    assert (Bf : b <> fl) by (apply (Nr OLP._gFreeObjectList); [ cbn; auto | exact Hf ]).
    assert (Bb : b <> bpg) by (apply (Nr area._gObjParentGraphNode); [ cbn; auto | exact Hb ]).
    split; [ split | split ].
    - intros [(E & _) | (E & _)]; [ exact (N1 E) | exact (Bb E) ].
    - intros [(E & _) | [E | E]]; [ exact (N1 E) | exact (Bl E) | exact (Bf E) ].
    - left. exact N1.
    - intros (id & Hin & Hs). apply N2. exists id. split; [ apply in_or_app; right; exact Hin | exact Hs ].
  Qed.
  (* the written ids avoid a checked list *)
  Lemma xs_av : forall l, (forall x, In x ws -> notin l x = true) -> forallb (notin l) links3 = true ->
    forall id, In id l -> existsb (Pos.eqb id) xs = false.
  Proof.
    intros l H1 H2 id Hin. destruct (existsb (Pos.eqb id) xs) eqn:E; [ exfalso | reflexivity ].
    apply existsb_exists in E as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
    apply in_app_or in Hx as [Hx | Hx].
    - exact (notin_ne _ _ (proj1 (forallb_forall _ _) H2 id Hx) id Hin eq_refl).
    - exact (notin_ne _ _ (H1 id Hx) id Hin eq_refl).
  Qed.
  Lemma ws_and : forall x, In x ws -> notin core_ids x = true /\ notin lvl_rd_ids x = true /\ notin misc_ids x = true
    /\ notin PollKeep.ow_ids x = true /\ notin (map BhvVM.v_s BhvVM.vm_tab) x = true.
  Proof.
    intros x Hx. pose proof (proj1 (forallb_forall _ _) Hws x Hx) as A. cbv beta in A.
    apply andb_prop in A as [A A5]. apply andb_prop in A as [A A4]. apply andb_prop in A as [A A3].
    apply andb_prop in A as [A1 A2]. auto.
  Qed.
  Lemma LGs : forall id b, Genv.find_symbol G id = Some b -> id <> OLP._gObjectPool ->
    existsb (Pos.eqb id) xs = false -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros id b Hs N1 N2. apply LG; [ exact (SNE _ _ _ _ Hs Hp N1) | ].
    intros (x & Hx & Hs'). assert (E : x = id) by (eapply Genv.genv_vars_inj; eassumption). subst x.
    assert (E : existsb (Pos.eqb id) xs = true) by (apply existsb_exists; exists id; split; [ exact Hx | apply Pos.eqb_refl ]).
    congruence.
  Qed.
  Lemma mi : forall id, In id misc_ids -> existsb (Pos.eqb id) xs = false.
  Proof. apply xs_av; [ intros x Hx; exact (proj1 (proj2 (proj2 (ws_and x Hx)))) | vm_compute; reflexivity ]. Qed.
  Lemma LM : forall id b, Genv.find_symbol G id = Some b -> In id misc_ids -> id <> OLP._gObjectPool ->
    forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof. intros id b Hs Hin N. exact (LGs id b Hs N (mi id Hin)). Qed.
  Lemma LBM : forall ch z, Mem.load ch g1 bm z = Mem.load ch g bm z.
  Proof. apply (LM _ _ Hbm_sym); [ cbn; auto | vm_compute; discriminate ]. Qed.
  Lemma LDy : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros b Hbd. assert (NS : forall id, Genv.find_symbol G id <> Some b).
    { intros id Hs. pose proof (Genv.genv_symb_range _ _ Hs) as R0. unfold Plt, Ple in R0, Hbd. lia. }
    apply LG; [ intros ->; exact (NS _ Hp) | intros (id & _ & Hs); exact (NS _ Hs) ].
  Qed.

  (* another slot's cells, off the links *)
  Lemma LP : forall j ch off, j <> k -> 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (off + size_chunk ch <= 4 \/ (16 <= off /\ off + size_chunk ch <= 96) \/ 104 <= off) ->
    Mem.load ch g1 pool (j * OW.OSZ + off) = Mem.load ch g pool (j * OW.OSZ + off).
  Proof.
    intros j ch off Nj A B C. apply ld_u. intros z' Hz'.
    split; [ split | split ].
    - intros [(_ & j' & _ & Hj) | (E & _)]; [ | exact (Hpb E) ].
      unfold ObjWorld.G_PREV, ObjWorld.G_CHILD, OW.OSZ in *.
      destruct (Z.lt_trichotomy j' j) as [H | [-> | H]]; [ nia | lia | nia ].
    - intros [(_ & j' & _ & Hj) | [E | E]]; [ | exact (Hpl E) | exact (Hpf E) ].
      unfold ObjWorld.O_NEXT, ObjWorld.O_PREV, OW.OSZ in *.
      destruct (Z.lt_trichotomy j' j) as [H | [-> | H]]; [ nia | lia | nia ].
    - unfold ObjCreate.KP. right. unfold OW.OSZ in *.
      destruct (Z.lt_trichotomy j k) as [H | [E | H]]; [ left; nia | contradiction | right; left; nia ].
    - intros (id & Hin & Hs). assert (E : id = OLP._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption).
      subst id. destruct (ws_and _ Hin) as (_ & _ & A3 & _).
      exact (notin_ne _ _ A3 OLP._gObjectPool ltac:(cbn; auto) eq_refl).
  Qed.

  Lemma Uj : forall j, 0 <= j < OW.NSLOT -> u (Ptrofs.repr (j * OW.OSZ)) = j * OW.OSZ.
  Proof.
    intros j Hj. apply Ptrofs.unsigned_repr. unfold OW.NSLOT, OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia.
  Qed.

  (* ---- mem_ok ---- *)
  Lemma ok1 : mem_ok_lp bm MWF g1.
  Proof.
    destruct HP as ((Hv & Hnt & M) & _).
    assert (Hbc_bm : bc <> bm) by (apply (SNE _ _ _ _ Hbc_sym Hbm_sym); vm_compute; discriminate).
    split; [ unfold Mem.valid_block; rewrite NB; exact Hv | split ].
    - intros v L. rewrite LBM in L. exact (Hnt v L).
    - apply (MWF_real_transfer lp bm bc oc0 SafeB Hbc_bm g g1); [ | | | exact R7' | exact M ].
      + intros b H. unfold Mem.valid_block. rewrite NB. exact H.
      + intros v L. rewrite LBM in L. exact (mwf_real_inp lp bm bc oc0 SafeB g M v L).
      + intros ch x ofs v Hx L.
        destruct Hx as [ (-> & _) | [ -> | [ H | [ H | [ H | [ (gid & Hkt & H) | H ] ] ] ] ] ].
        * rewrite LBM in L. exact L.
        * rewrite (LM _ _ Hbc_sym) in L by (first [ cbn; tauto | vm_compute; discriminate ]). exact L.
        * rewrite (LM _ _ H) in L by (first [ cbn; tauto | vm_compute; discriminate ]). exact L.
        * rewrite (LM _ _ H) in L by (first [ cbn; tauto | vm_compute; discriminate ]). exact L.
        * rewrite (LM _ _ H) in L by (first [ cbn; tauto | vm_compute; discriminate ]). exact L.
        * assert (A2 : gid <> OLP._gObjectPool) by (intros ->; vm_compute in Hkt; discriminate Hkt).
          rewrite (LM _ _ H) in L; [ exact L | | exact A2 ].
          unfold misc_ids. apply in_or_app. right. exact (MtxfBody.mem_id_In _ _ Hkt).
        * rewrite (LM _ _ H) in L by (first [ cbn; tauto | vm_compute; discriminate ]). exact L.
  Qed.

  (* ---- the A gate ---- *)
  Lemma ad1 : a_down_real bm g1 = false.
  Proof.
    destruct HP as (Ok & _ & HD & _). pose proof Ok as (_ & _ & HM). pose proof HM as (_ & _ & R2 & _).
    rewrite <- HD. unfold a_down_real. rewrite (LBM Mptr 156).
    destruct (Mem.load Mptr g bm 156) as [v0 |] eqn:E; [ | reflexivity ].
    destruct v0; try reflexivity. destruct (R2 _ _ eq_refl) as (-> & _).
    rewrite (LM _ _ Hbc_sym); [ reflexivity | cbn; tauto | vm_compute; discriminate ].
  Qed.

  (* ---- plat_still ---- *)
  Lemma ps1 : PlatformKeep.plat_still lp g1.
  Proof.
    destruct HP as (_ & _ & _ & Hst & _).
    intros bp v0 Hbp Hl0. rewrite (LM _ _ Hbp) in Hl0 by (first [ cbn; tauto | vm_compute; discriminate ]).
    destruct (Hst bp v0 Hbp Hl0) as [Hz | (pb & po & -> & Hpb0 & Hk0 & Hal)]; [ left; exact Hz | right ].
    rewrite Hp in Hpb0. injection Hpb0 as <-.
    exists pool, po. split; [ reflexivity | split; [ exact Hp | split; [ | exact Hal ] ] ].
    intros kk Hkk. destruct Hal as (j & Hj & Ej).
    assert (Hkr : 35 <= kk <= 37) by (cbn in Hkk; lia).
    specialize (Hk0 kk Hkk). cbn [Mem.loadv] in Hk0 |- *.
    assert (Eu : u (Ptrofs.add po (Ptrofs.repr (136 + 4 * kk))) = j * OW.OSZ + (136 + 4 * kk)).
    { rewrite Ptrofs.add_unsigned, Ej, (Ptrofs.unsigned_repr (136 + 4 * kk))
        by (change Ptrofs.max_unsigned with 4294967295; lia).
      unfold OW.OSZ. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295; lia. }
    rewrite Eu in Hk0 |- *.
    destruct (Z.eq_dec j k) as [-> | Nj].
    - destruct Hav as [A | A]; [ exact (A kk Hkk) | exfalso ].
      apply (A bp Hbp). rewrite Hl0. unfold OW.slot_v. do 2 f_equal.
      rewrite <- (Ptrofs.repr_unsigned po), Ej. reflexivity.
    - rewrite LP; [ exact Hk0 | exact Nj | lia | unfold OW.OSZ; cbn [size_chunk]; lia | right; right; lia ].
  Qed.

  (* ---- obj_w ---- *)
  Lemma ow1 : OW.obj_w G bm g1.
  Proof.
    destruct HP as (_ & _ & _ & _ & _ & How).
    destruct How as (pool' & la' & fl' & gol & gmo & sdp & gdi & rs0 & fs0 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite Hf in S3. injection S3 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr0. rewrite Hr in Hr0. injection Hr0 as <-.
    pose proof (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C) as Hf0. rewrite Hfr in Hf0. injection Hf0 as <-.
    exists pool, la, fl, gol, gmo, sdp, gdi, (ObjRing.upd rs i (nth i rs [] ++ [k])), fs.
    do 7 (split; [ assumption | ]).
    apply (SpawnOw.obj_w_spawn G bm pool la fl gol gmo sdp gdi g g1 rs k fs i c bsc Hp Hl S4 S5 S6 C Hk Hi Hc Hbsc
             Hfresh Hr1 Hf1 Hg1 Hsp).
    - intros id b Hin Hn Hs. apply (LGs id b Hs); [ intros ->; vm_compute in Hn; discriminate Hn | ].
      destruct (existsb (Pos.eqb id) xs) eqn:E; [ exfalso | reflexivity ].
      apply existsb_exists in E as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
      apply in_app_or in Hx as [Hx | Hx].
      + unfold links3 in Hx. cbn [In] in Hx.
        destruct Hx as [<- | [<- | [<- | []]]]; vm_compute in Hn; discriminate Hn.
      + destruct (ws_and _ Hx) as (_ & _ & _ & A4 & _). exact (notin_ne _ _ A4 id Hin eq_refl).
    - exact LDy.
    - intros z _. apply LBM.
    - intros s b Hin Hs. apply (LGs s b Hs).
      + intros ->. refine (notin_ne (map BhvVM.v_s BhvVM.vm_tab) OLP._gObjectPool _ _ Hin eq_refl). vm_compute. reflexivity.
      + refine (xs_av _ _ _ s Hin); [ intros x Hx; exact (proj2 (proj2 (proj2 (proj2 (ws_and x Hx))))) | vm_compute; reflexivity ].
    - intros j Nj ch off A B. apply LP; [ exact Nj | lia | exact B | right; right; exact A ].
  Qed.
End PC.
