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
(*   - SpawnOw.child_at: the script is live, unpinned, its ring neither   *)
(*     9 nor 11 (child_ok computes it; spawn_children lists them).        *)
(* Asked of the entry: SpawnOw.no_surf_at, no surface names slot k.       *)
(* Position, angle, scale, velocity, hitbox, behaviour params are free.   *)
(* Users: the script commands SPAWN_CHILD / SPAWN_WATER_DROPLET           *)
(* (SpawnRow); the natives' spawn_object calls next.                      *)
(* ====================================================================== *)

From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require debug surface_load object_list_processor level_update mario
  area behavior_script interaction platform_displacement.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.PermWalk Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjCreate PollKeep PlatformKeep BhvVM
  ClearKeep BhvStep SpawnOw FullPool UnloadOw UnloadSharp UnloadObj CapAudio LsContract ObjLoop.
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
Definition ws_ok1 (ws : list ident) : bool :=
  forallb (fun g => notin core_ids g && notin misc_ids g && notin PollKeep.ow_ids g
                    && notin (map BhvVM.v_s BhvVM.vm_tab ++ OW.BH3) g) ws.
(* lvl_w's ids: none of them, or the sound blocks aud_w reads *)
Definition ws_lv (ws : list ident) : bool :=
  forallb (fun g => notin lvl_rd_ids g || negb (notin aud_ls_ids g)) ws.
Definition ws_ok (ws : list ident) : bool :=
  ws_ok1 ws && forallb (notin lvl_rd_ids) ws.
(* the two script handlers' globals: the script cursor, the random seed *)
Lemma ws2_ok : ws_ok [behavior_script._gCurBhvCommand; behavior_script._gRandomSeed16] = true.
Proof. vm_compute. reflexivity. Qed.
(* unload_object's sound state (an eviction from the full pool) *)
Lemma wsu_ok : ws_ok1 UnloadObj.ws_u = true /\ ws_lv UnloadObj.ws_u = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma links_ok : forallb (fun g => notin core_ids g && notin lvl_rd_ids g && notin misc_ids g
                    && notin (map BhvVM.v_s BhvVM.vm_tab ++ OW.BH3) g) links3 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma notin_ne : forall l g, notin l g = true -> forall x, In x l -> x <> g.
Proof.
  intros l g H x Hx ->. unfold notin in H. apply negb_true_iff in H.
  assert (E : existsb (Pos.eqb g) l = true) by (apply existsb_exists; exists g; split; [ exact Hx | apply Pos.eqb_refl ]).
  congruence.
Qed.

Section PC.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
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
  Hypothesis Hws : ws_ok1 ws = true.
  Notation xs := (links3 ++ ws).

  Variables (g g1 : mem) (k : Z) (bsc : block).
  Hypothesis HP : Pobjc g.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.
  Hypothesis PB : BhvStep.pback g g1.
  Hypothesis U : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z
                   /\ ObjCreate.KP pool (k * OW.OSZ) b z /\ ~ rgb lp ws b) g g1.
  Hypothesis CL : forall gp, closed_by gp g -> gp pool <> None ->
    (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' g1.
  Hypothesis R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr g1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b'.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Hypothesis Hty : exists t, Mem.load Mint32 g1 pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t)
        /\ In (Int.unsigned t) wmotr_interact_types
        /\ Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE.
  (* the angle velocities (read while plat_still is carried): zero, or not
     the platform's, or unchanged *)
  Hypothesis Hav : ClearKeep.pflag = true ->
    (forall a, In a OW.ANGV -> Mem.load Mint32 g1 pool (k * OW.OSZ + (136 + 4 * a)) = Some (Vint Int.zero))
    \/ (forall bp, Genv.find_symbol G platform_displacement._gMarioPlatform = Some bp ->
          Mem.load Mint32 g bp 0 <> Some (OW.slot_v pool k))
    \/ (forall a, In a OW.ANGV -> Mem.load Mint32 g1 pool (k * OW.OSZ + (136 + 4 * a))
                                = Mem.load Mint32 g pool (k * OW.OSZ + (136 + 4 * a))).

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
  Lemma ws_and : forall x, In x ws -> notin core_ids x = true /\ notin misc_ids x = true
    /\ notin PollKeep.ow_ids x = true /\ notin (map BhvVM.v_s BhvVM.vm_tab ++ OW.BH3) x = true.
  Proof.
    intros x Hx. pose proof (proj1 (forallb_forall _ _) Hws x Hx) as A. cbv beta in A.
    apply andb_prop in A as [A A5]. apply andb_prop in A as [A A4]. apply andb_prop in A as [A1 A3]. auto.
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
  Proof. apply xs_av; [ intros x Hx; exact (proj1 (proj2 (ws_and x Hx))) | vm_compute; reflexivity ]. Qed.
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
      subst id. destruct (ws_and _ Hin) as (_ & A3 & _).
      exact (notin_ne _ _ A3 OLP._gObjectPool ltac:(cbn; auto) eq_refl).
  Qed.

  (* every slot's node type, k's too (ObjCreate.KP holds bytes 0-1) *)
  Lemma L24 : forall j, 0 <= j < OW.NSLOT ->
    Mem.load Mint16signed g1 pool (j * OW.OSZ + 0) = Mem.load Mint16signed g pool (j * OW.OSZ + 0).
  Proof.
    intros j Hj. destruct (Z.eq_dec j k) as [-> | Nj].
    2: { apply LP; [ exact Nj | lia | unfold OW.OSZ; cbn [size_chunk]; lia | left; cbn [size_chunk]; lia ]. }
    apply ld_u. intros z' Hz'. cbn [size_chunk] in Hz'.
    split; [ split | split ].
    - intros [(_ & j' & _ & Hj') | (E & _)]; [ | exact (Hpb E) ].
      unfold ObjWorld.G_PREV, ObjWorld.G_CHILD, OW.OSZ in *. lia.
    - intros [(_ & j' & _ & Hj') | [E | E]]; [ | exact (Hpl E) | exact (Hpf E) ].
      unfold ObjWorld.O_NEXT, ObjWorld.O_PREV, OW.OSZ in *. lia.
    - unfold ObjCreate.KP, OW.OSZ in *. lia.
    - intros (id & Hin & Hs). assert (E : id = OLP._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption).
      subst id. destruct (ws_and _ Hin) as (_ & A3 & _).
      exact (notin_ne _ _ A3 OLP._gObjectPool ltac:(cbn; auto) eq_refl).
  Qed.

  Lemma Uj : forall j, 0 <= j < OW.NSLOT -> u (Ptrofs.repr (j * OW.OSZ)) = j * OW.OSZ.
  Proof.
    intros j Hj. apply Ptrofs.unsigned_repr. unfold OW.NSLOT, OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia.
  Qed.

  (* ---- mem_ok (R15, the audio clause, is the caller's: ws may name audio
     blocks) ---- *)
  Lemma ok1 : aud_w G g1 -> mem_ok_lp bm MWF g1.
  Proof.
    intros Hau. destruct HP as ((Hv & Hnt & M) & _).
    assert (Hbc_bm : bc <> bm) by (apply (SNE _ _ _ _ Hbc_sym Hbm_sym); vm_compute; discriminate).
    split; [ unfold Mem.valid_block; rewrite NB; exact Hv | split ].
    - intros v L. rewrite LBM in L. exact (Hnt v L).
    - apply (MWF_real_transfer lp bm bc oc0 SafeB Hbc_bm g g1); [ | | | exact R7' | | exact M ].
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
      + intros _. exact Hau.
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
  Lemma ps1 : ClearKeep.plat_st lp g1.
  Proof.
    destruct HP as (_ & _ & _ & Hst & _).
    unfold ClearKeep.plat_st in *. destruct ClearKeep.pflag eqn:Pf; [ | exact I ].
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
    - destruct (Hav eq_refl) as [A | [A | A]]; [ exact (A kk Hkk) | exfalso | rewrite (A kk Hkk); exact Hk0 ].
      apply (A bp Hbp). rewrite Hl0. unfold OW.slot_v. do 2 f_equal.
      rewrite <- (Ptrofs.repr_unsigned po), Ej. reflexivity.
    - rewrite LP; [ exact Hk0 | exact Nj | lia | unfold OW.OSZ; cbn [size_chunk]; lia | right; right; lia ].
  Qed.

  (* ---- lvl_w: the sound blocks by aud_w, the rest unchanged ---- *)
  Lemma lvl1 : ws_lv ws = true -> aud_w G g1 -> lvl_w G g1.
  Proof.
    intros Hlv Ha. destruct HP as (_ & (_ & _ & _ & _ & _ & _ & Hlvl) & _).
    apply (lvl_w_unch_na G g g1); [ | | exact Ha | exact Hlvl ].
    - intros b ch z Hb' Na.
      destruct (lvl_rd_cases G g b Hlvl (or_introl Hb')) as [(id & Hin & Hs) | NS].
      + apply (LGs id b Hs); [ intros ->; vm_compute in Hin; repeat (destruct Hin as [E | Hin]; [ discriminate E | ]); exact Hin | ].
        destruct (existsb (Pos.eqb id) xs) eqn:E; [ exfalso | reflexivity ].
        apply existsb_exists in E as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
        apply in_app_or in Hx as [Hx | Hx].
        * assert (A : forallb (notin lvl_rd_ids) links3 = true) by (vm_compute; reflexivity).
          exact (notin_ne _ _ (proj1 (forallb_forall _ _) A id Hx) id Hin eq_refl).
        * pose proof (proj1 (forallb_forall _ _) Hlv id Hx) as A. cbv beta in A. apply orb_prop in A as [A | A];
            [ exact (notin_ne _ _ A id Hin eq_refl) | ].
          unfold notin in A. rewrite negb_involutive in A. apply existsb_exists in A as (x & Hx' & Ex).
          apply Pos.eqb_eq in Ex. subst x. exact (Na (ex_intro _ id (conj Hx' Hs))).
      + apply LG; [ intros ->; exact (NS _ Hp) | intros (id & _ & Hs); exact (NS _ Hs) ].
    - intros ab Hab z _. apply (LM _ _ Hab); [ cbn; tauto | vm_compute; discriminate ].
  Qed.
  Lemma aud1 : forallb (notin lvl_rd_ids) ws = true -> aud_w G g1.
  Proof.
    intros Hn. destruct HP as (_ & (_ & _ & _ & _ & _ & _ & Hlvl) & _).
    apply (aud_w_unch G g g1); [ | exact (lvl_w_aud G g Hlvl) ].
    intros b ch z (id & Hin & Hs).
    assert (Hin' : In id lvl_rd_ids) by (unfold lvl_rd_ids; apply in_or_app; right; apply in_or_app; right; exact Hin).
    apply (LGs id b Hs); [ intros ->; vm_compute in Hin; repeat (destruct Hin as [E | Hin]; [ discriminate E | ]); exact Hin | ].
    apply (xs_av lvl_rd_ids); [ exact (proj1 (forallb_forall _ _) Hn) | vm_compute; reflexivity | exact Hin' ].
  Qed.

  Section CORE.
  (* the slot is not Mario's, nor the pole / cannon he is on; obj_w and
     lvl_w at the end are the caller's *)
  Hypothesis Nm : forall gmo, Genv.find_symbol G OLP._gMarioObject = Some gmo -> Mem.load Mint32 g gmo 0 <> Some (OW.slot_v pool k).
  Hypothesis Nus : forall a, Mem.load Mint32 g bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
    Mem.load Mint32 g bm USED_OFF <> Some (OW.slot_v pool k).
  Hypothesis How1 : OW.obj_w G bm g1.
  Hypothesis Hlv1 : lvl_w G g1.

  (* ---- PhiW ---- *)
  Lemma phi1 : phiw lp bm g1.
  Proof.
    destruct HP as (Ok & Hphi & _ & _ & _ & How). pose proof Ok as (_ & _ & HM).
    destruct How as (pool' & la' & fl' & gol & gmo & sdp & gdi & rs0 & fs0 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite Hf in S3. injection S3 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & Lb & _).
    pose proof (proj1 (ObjRing.rings_iff pool g la rs0 Hpl) Hr) as (Hlen & Henc).
    assert (Rkm : 0 <= km < OW.NSLOT).
    { destruct (Henc 0%nat ltac:(unfold OW.NLIST; lia)) as (_ & Hch & _).
      exact (ObjRing.chain_range pool g _ _ _ Hch km Hkm). }
    assert (Nk : km <> k) by (intros ->; exact (Nm gmo S5 Lg)).
    assert (Ukm : u (Ptrofs.repr (km * OW.OSZ)) = km * OW.OSZ) by exact (Uj km Rkm).
    assert (Lmo : Mem.load Mint32 g bm 136 = Some (Vptr pool (Ptrofs.repr (km * OW.OSZ)))) by exact Lb.
    pose proof Hphi as (Hh & Hw & Hmo & Hff & Hu & Haw & Hlvl).
    pose proof Hff as (Hgn & (dw & FWF) & _). pose proof (ff_W _ _ _ _ FWF) as W.
    pose proof (phiw_surf_apart lp bm xs g Hphi) as RSA.
    assert (HXs : forall id, In id xs -> existsb (Pos.eqb id) core_ids = false).
    { intros id Hin. pose proof (xs_av core_ids (fun x Hx => proj1 (ws_and x Hx)) ltac:(vm_compute; reflexivity)) as A.
      destruct (existsb (Pos.eqb id) core_ids) eqn:E; [ exfalso | reflexivity ].
      apply existsb_exists in E as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
      specialize (A id Hx). assert (E : existsb (Pos.eqb id) xs = true)
        by (apply existsb_exists; exists id; split; [ exact Hin | apply Pos.eqb_refl ]). congruence. }
    assert (Nbm : ~ rgb lp xs bm).
    { intros (x & Hx & Hs). assert (E : x = level_update._gMarioStates) by (eapply Genv.genv_vars_inj; eassumption).
      subst x. assert (E : existsb (Pos.eqb level_update._gMarioStates) xs = true)
        by (apply existsb_exists; exists level_update._gMarioStates; split; [ exact Hx | apply Pos.eqb_refl ]).
      rewrite (mi level_update._gMarioStates ltac:(cbn; auto)) in E. discriminate E. }
    assert (Npl : ~ rgb lp xs pool).
    { intros (x & Hx & Hs). assert (E : x = OLP._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption).
      subst x. assert (E : existsb (Pos.eqb OLP._gObjectPool) xs = true)
        by (apply existsb_exists; exists OLP._gObjectPool; split; [ exact Hx | apply Pos.eqb_refl ]).
      rewrite (mi OLP._gObjectPool ltac:(cbn; auto)) in E. discriminate E. }
    assert (Bpl : bm <> pool) by (apply (SNE _ _ _ _ Hbm_sym Hp); vm_compute; discriminate).
    assert (RGa : forall b, rgb lp xs b -> b <> pool /\ AnimWorld.tab_apart G g b).
    { intros b Hrb. split; [ intros ->; exact (Npl Hrb) | ]. destruct Hrb as (id & _ & Hs).
      exact (AnimWorld.tab_apart_global G g _ _ _ b (Genv.genv_symb_range _ _ Hs) W). }
    set (Q := fun co : ptrofs => exists j, 0 <= j < OW.NSLOT /\ j <> k /\ u co = j * OW.OSZ).
    set (Qy := fun co : ptrofs => u co = k * OW.OSZ).
    assert (SQ : forall v1 co, OW.slot_ptr pool v1 -> v1 = Vptr pool co -> Q co \/ Qy co).
    { intros v1 co [-> | (j & Hj & ->)] E; [ discriminate E | ].
      unfold OW.slot_v in E. injection E as <-.
      destruct (Z.eq_dec j k) as [-> | Nj]; [ right; exact (Uj k Hk) | left ].
      exists j. exact (conj Hj (conj Nj (Uj j Hj))). }
    assert (NB' : Ple (Mem.nextblock g) (Mem.nextblock g1)) by (rewrite NB; apply Ple_refl).
    assert (PM : forall b o k0 p, Plt b (Mem.nextblock g) -> Mem.perm g b o k0 p -> Mem.perm g1 b o k0 p)
      by (intros b o k0 p Hb' Hp'; exact (proj2 (PB b o k0 p Hb') Hp')).
    assert (LD : forall ch b z, ~ rgb lp xs b -> b <> bm ->
              (b <> pool \/ owinc Q (Ptrofs.repr (km * OW.OSZ)) ch z) -> Mem.load ch g1 b z = Mem.load ch g b z).
    { intros ch b z Hrb _ Hor. destruct (eq_block b pool) as [-> | Np]; [ | exact (LG b Np Hrb ch z) ].
      destruct Hor as [Nb | Hq]; [ congruence | ].
      unfold owinc in Hq. rewrite Ukm in Hq. pose proof (size_chunk_pos ch).
      assert (LPw : forall j, j <> k -> j * 608 <= z -> z + size_chunk ch <= j * 608 + 608 ->
                 (z + size_chunk ch <= j * 608 + 4 \/ (j * 608 + 16 <= z /\ z + size_chunk ch <= j * 608 + 96)
                  \/ j * 608 + 104 <= z) -> Mem.load ch g1 pool z = Mem.load ch g pool z).
      { intros j Nj A1 A2 A3. replace z with (j * OW.OSZ + (z - j * 608)) by (unfold OW.OSZ; lia).
        apply LP; [ exact Nj | lia | unfold OW.OSZ; lia | lia ]. }
      unfold OW.OSZ in *.
      destruct Hq as [Hq | [Hq | [Hq | [Hq | (co & (j & Hj & Nj & Ec) & _ & Hq)]]]].
      - apply (LPw km Nk); lia.
      - apply (LPw km Nk); lia.
      - apply (LPw km Nk); lia.
      - destruct Hq as (Hw1 & Hw2 & _). apply (LPw km Nk); lia.
      - rewrite Ec in Hq. destruct Hq as (Hw1 & Hw2 & _). apply (LPw j Nj); lia. }
    assert (LPk : forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
              (off + size_chunk ch <= 4 \/ (16 <= off /\ off + size_chunk ch <= 96) \/ 104 <= off) ->
              Mem.load ch g1 pool (km * OW.OSZ + off) = Mem.load ch g pool (km * OW.OSZ + off))
      by (intros ch off; exact (LP km ch off Nk)).
    assert (FR : forall bt0 ot0 kk, In kk hs_ids ->
              Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + 60) = Some (Vptr bt0 ot0) ->
              Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + 72) = Some (Vint Int.zero) ->
              (exists f, -1 <= f <= hs_le kk
                 /\ Mem.load Mint16signed g pool (u (Ptrofs.repr (km * OW.OSZ)) + 64) = Some (Vint (Int.repr f))) ->
              buf_ok g bt0 ot0 kk -> u ot0 + BUFSZ < Ptrofs.modulus ->
              exists f, -1 <= f <= hs_le kk
                /\ Mem.load Mint16signed g1 pool (u (Ptrofs.repr (km * OW.OSZ)) + 64) = Some (Vint (Int.repr f))).
    { intros bt0 ot0 kk _ _ _ (f & Rf & L64) _ _. exists f. split; [ exact Rf | ]. rewrite Ukm in *.
      rewrite LPk; [ exact L64 | lia | unfold OW.OSZ; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]. }
    assert (CKo : forall i0 cb co, 0 <= i0 < 4 ->
              Mem.load Mint32 g1 pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i0) = Some (Vptr cb co) ->
              Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i0) = Some (Vptr cb co)
              \/ (cb = pool /\ coll_new bm g pool (Ptrofs.repr (km * OW.OSZ)) Q co)).
    { intros i0 cb co Hi0 HL. left. rewrite Ukm in *. unfold COLL_OFF in *. rewrite <- Z.add_assoc in HL |- *.
      rewrite LPk in HL; [ exact HL | lia | unfold OW.OSZ; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]. }
    assert (CKn : forall n0, Mem.load Mint16signed g pool (u (Ptrofs.repr (km * OW.OSZ)) + NUMCOLL_OFF) = Some (Vint n0) ->
              exists n', Mem.load Mint16signed g1 pool (u (Ptrofs.repr (km * OW.OSZ)) + NUMCOLL_OFF) = Some (Vint n')
              /\ (n' = n0 \/ 0 <= Int.signed n' <= 4)
              /\ forall i0 v1, 0 <= i0 < Int.signed n' -> i0 < 4 ->
                   Mem.load Mint32 g1 pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i0) = Some v1 ->
                   (exists n1, Mem.load Mint16signed g pool (u (Ptrofs.repr (km * OW.OSZ)) + NUMCOLL_OFF) = Some (Vint n1)
                      /\ i0 < Int.signed n1
                      /\ Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i0) = Some v1)
                   \/ (exists co, v1 = Vptr pool co /\ coll_new bm g pool (Ptrofs.repr (km * OW.OSZ)) Q co)).
    { intros n0 Ln. rewrite Ukm in *. unfold NUMCOLL_OFF, COLL_OFF in *. exists n0.
      split; [ rewrite LPk; [ exact Ln | lia | unfold OW.OSZ; cbn [size_chunk]; lia | cbn [size_chunk]; lia ] | ].
      split; [ left; reflexivity | ].
      intros i0 v1 Hi0 Hi4 HL. left. exists n0. split; [ exact Ln | split; [ lia | ] ].
      rewrite <- Z.add_assoc in HL |- *.
      rewrite LPk in HL; [ exact HL | lia | unfold OW.OSZ; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]. }
    assert (QC : forall i1 co, 0 <= i1 < 4 ->
              Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i1) = Some (Vptr pool co) ->
              Q co \/ (fun _ : ptrofs => False) co \/ Qy co).
    { intros i1 co Hi1 Lc. rewrite Ukm in Lc.
      destruct (OW.ow_mcoll _ _ _ _ _ _ _ _ _ _ _ _ C km Rkm Lg i1 Hi1) as (v1 & Lv & Sv).
      unfold OW.O_COLLS, COLL_OFF in *. rewrite Lc in Lv. injection Lv as <-.
      destruct (SQ _ co Sv eq_refl) as [H | H]; [ left; exact H | right; right; exact H ]. }
    (* usedObj is not the free slot *)
    assert (QU : forall a uo, Mem.load Mint32 g bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
              Mem.load Mint32 g bm USED_OFF = Some (Vptr pool uo) -> Q uo \/ (fun _ : ptrofs => False) uo).
    { intros a uo La Ha Lu. destruct (OW.ow_stale _ _ _ _ _ _ _ _ _ _ _ _ C 128 ltac:(right; right; left; reflexivity)) as (v1 & Lv & Sv).
      unfold USED_OFF in Lu. rewrite Lu in Lv. injection Lv as <-.
      destruct (SQ _ uo Sv eq_refl) as [H | H]; [ left; exact H | exfalso ].
      apply (Nus a La Ha). unfold USED_OFF. rewrite Lu. unfold OW.slot_v. do 2 f_equal.
      unfold Qy in H. rewrite <- (Ptrofs.repr_unsigned uo), H. reflexivity. }
    assert (QyK : forall co, Qy co ->
              (pool <> pool \/ co = Ptrofs.repr (km * OW.OSZ) \/ u co + OBJ_SIZE <= u (Ptrofs.repr (km * OW.OSZ))
               \/ u (Ptrofs.repr (km * OW.OSZ)) + OBJ_SIZE <= u co) ->
              coll_obj_ok g (Vptr pool co) -> coll_obj_ok g1 (Vptr pool co)).
    { intros co Eq _ _. destruct Hty as (t & Lt & It & T1 & T2).
      exists pool, co, t. unfold Qy in Eq. rewrite Eq.
      split; [ reflexivity | split; [ exact Lt | split; [ exact It | ] ] ].
      split; intros E; exfalso; [ exact (T1 E) | exact (T2 E) ]. }
    pose proof (OW.ow_mcoll _ _ _ _ _ _ _ _ _ _ _ _ C km Rkm Lg) as Cm.
    assert (Co : forall i0 cb co, 0 <= i0 < 4 ->
              Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + FFW_COLL + 4 * i0) = Some (Vptr cb co) -> cb = pool).
    { intros i0 cb co Hi0 HL. rewrite Ukm in HL. destruct (Cm i0 Hi0) as (v & Lv & Sv).
      change FFW_COLL with OW.O_COLLS in HL. rewrite HL in Lv. injection Lv as <-.
      destruct Sv as [E | (j & _ & E)]; [ discriminate E | unfold OW.slot_v in E; injection E as -> _; reflexivity ]. }
    assert (SNB : forall sb so, Mem.load Mint32 g bm FLOOR_OFF = Some (Vptr sb so) -> sb <> bm).
    { destruct Hff as (_ & EX & _). ffw_unpack EX. intros sb so Hl0 Esb. subst sb.
      change FFW_FLOOR with FLOOR_OFF in Lf. rewrite Hl0 in Lf. injection Lf as <-.
      destruct Wf as [(b & o & E & _ & _ & _ & Nr) | E]; [| exfalso; congruence]. injection E as E _. subst b.
      apply (RegRange.wreg_off _ _ _ _ Nr). exists Ptrofs.zero. left. reflexivity. }
    Ltac fin_ H := first [ eassumption | exact (fun ch z (_ : bmk ch z) => LBM ch z) | solve [ intros ? [] ] | solve [ intros ? ? [] ] ].
    split; [ eapply k_hic with (Q := Q); [ .. | exact Hh ]; fin_ I | ].
    split; [ eapply k_worldc with (Q := Q) (Qt := fun _ : ptrofs => False) (Qy := Qy);
             [ .. | exact Hw | exact Hmo | exact RSA | exact SNB | exact Co ]; fin_ I | ].
    split; [ eapply k_mobjc with (Q := Q); [ .. | exact Hmo ]; fin_ I | ].
    split; [ eapply k_ffw with (Q := Q); [ .. | exact Hff ]; fin_ I | ].
    split; [ eapply k_usedc with (Q := Q) (Qy := fun _ : ptrofs => False); [ .. | exact Hu ]; fin_ I | ].
    split; [ eapply k_anim_w with (Q := Q); [ .. | exact Hff | exact Haw ]; fin_ I | ].
    exact Hlv1.
  Qed.

  Theorem pobjc_core : Pobjc g1.
  Proof.
    pose proof phi1 as P1.
    exact (conj (ok1 (lvl_w_aud G g1 Hlv1)) (conj P1 (conj ad1 (conj ps1 (conj (phiw_surf_apart lp bm _ g1 P1) How1))))).
  Qed.
  End CORE.

  (* ---- the two lists' steps ---- *)
  Variables (rs : list (list Z)) (i : nat) (c : ident).
  Hypothesis Hr : OW.rings g pool la = Some rs.
  Hypothesis Hi : (i < OW.NLIST)%nat.
  Hypothesis Hc : SpawnOw.child_at G pool g g1 k c i.
  Hypothesis Hbsc : Genv.find_symbol G c = Some bsc.
  Hypothesis Hg1 : OW.gfx_ok G pool g1.

  (* a kept global of obj_w's list / a script *)
  Lemma Kow : forall id b, In id PollKeep.ow_ids -> existsb (Pos.eqb id) SpawnOw.unl_gids = false ->
    Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros id b Hin Hn Hs. apply (LGs id b Hs); [ intros ->; vm_compute in Hn; discriminate Hn | ].
    destruct (existsb (Pos.eqb id) xs) eqn:E; [ exfalso | reflexivity ].
    apply existsb_exists in E as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
    apply in_app_or in Hx as [Hx | Hx].
    + unfold links3 in Hx. cbn [In] in Hx.
      destruct Hx as [<- | [<- | [<- | []]]]; vm_compute in Hn; discriminate Hn.
    + destruct (ws_and _ Hx) as (_ & _ & A4 & _). exact (notin_ne _ _ A4 id Hin eq_refl).
  Qed.
  Lemma Kscr : forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ OW.BH3) -> Genv.find_symbol G s = Some b ->
    forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros s b Hin Hs. apply (LGs s b Hs).
    + intros ->. refine (notin_ne (map BhvVM.v_s BhvVM.vm_tab ++ OW.BH3) OLP._gObjectPool _ _ Hin eq_refl). vm_compute. reflexivity.
    + refine (xs_av _ _ _ s Hin); [ intros x Hx; exact (proj2 (proj2 (proj2 (ws_and x Hx)))) | vm_compute; reflexivity ].
  Qed.
End PC.

Section TWO.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Variables (pool la fl bpg : block).
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Variable ws : list ident.
  Notation KWs k := (fun b z => ObjAlloc.AKEEP pool la fl bpg b z
                   /\ ObjCreate.KP pool (k * OW.OSZ) b z /\ ~ rgb lp ws b).

  (* obj_w across the pop and the child's stores *)
  Lemma ow_pop : ws_ok1 ws = true -> forall g g1 rs k fs i c bsc gol gmo sdp gdi,
    Mem.nextblock g1 = Mem.nextblock g -> Mem.unchanged_on (KWs k) g g1 ->
    Genv.find_symbol G OLP._gObjectLists = Some gol -> Genv.find_symbol G OLP._gMarioObject = Some gmo ->
    Genv.find_symbol G debug._sDebugPage = Some sdp ->
    OW.ow_core G pool la fl gol gmo sdp gdi bm g rs (k :: fs) ->
    0 <= k < OW.NSLOT -> (i < OW.NLIST)%nat -> SpawnOw.child_at G pool g g1 k c i -> Genv.find_symbol G c = Some bsc ->
    SpawnOw.no_surf_at G pool g k ->
    OW.rings g1 pool la = Some (ObjRing.upd rs i (nth i rs [] ++ [k])) ->
    OW.free_list g1 pool fl = Some fs -> OW.gfx_ok G pool g1 -> SpawnOw.spawned_w G pool g1 k bsc ->
    OW.ow_core G pool la fl gol gmo sdp gdi bm g1 (ObjRing.upd rs i (nth i rs [] ++ [k])) fs.
  Proof.
    intros Hws g g1 rs k fs i c bsc gol gmo sdp gdi NB U S4 S5 S6 C Hk Hi Hc Hbsc Hfr Hr1 Hf1 Hg1 Hsp.
    apply (SpawnOw.obj_w_spawn G bm pool la fl gol gmo sdp gdi g g1 rs k fs i c bsc Hp Hl S4 S5 S6 C Hk Hi Hc Hbsc
             Hfr Hr1 Hf1 Hg1 Hsp).
    - eapply Kow; eassumption.
    - eapply LDy; eassumption.
    - intros z _. eapply LBM; eassumption.
    - eapply Kscr; eassumption.
    - intros j Nj ch off A B. eapply LP; try eassumption; [ lia | right; right; exact A ].
    - intros j Hj. eapply L24; eassumption.
    - intros j Nj. unfold OW.O_SCALEY. eapply LP; try eassumption; [ lia | unfold OW.OSZ; cbn [size_chunk]; lia | right; left; cbn [size_chunk]; lia ].
  Qed.

  Variables (g g1 : mem) (rs : list (list Z)) (k : Z) (fs : list Z) (i : nat) (c : ident) (bsc : block).
  Hypothesis HP : Pobjc g.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.
  Hypothesis PB : BhvStep.pback g g1.
  Hypothesis U : Mem.unchanged_on (KWs k) g g1.
  Hypothesis CL : forall gp, closed_by gp g -> gp pool <> None ->
    (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' g1.
  Hypothesis R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr g1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b'.
  Hypothesis Hr : OW.rings g pool la = Some rs.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Hypothesis Hi : (i < OW.NLIST)%nat.
  Hypothesis Hc : SpawnOw.child_at G pool g g1 k c i.
  Hypothesis Hbsc : Genv.find_symbol G c = Some bsc.
  Hypothesis Hg1 : OW.gfx_ok G pool g1.
  Hypothesis Hsp : SpawnOw.spawned_w G pool g1 k bsc.
  Hypothesis Hav : (forall a, In a OW.ANGV -> Mem.load Mint32 g1 pool (k * OW.OSZ + (136 + 4 * a)) = Some (Vint Int.zero))
    \/ (forall bp, Genv.find_symbol G platform_displacement._gMarioPlatform = Some bp ->
          Mem.load Mint32 g bp 0 <> Some (OW.slot_v pool k)).

  (* THE LEMMA: a slot off the free list *)
  Theorem spawn_pobjc : ws_ok ws = true -> OW.free_list g pool fl = Some (k :: fs) ->
    SpawnOw.no_surf_at G pool g k ->
    OW.rings g1 pool la = Some (ObjRing.upd rs i (nth i rs [] ++ [k])) -> OW.free_list g1 pool fl = Some fs ->
    Pobjc g1.
  Proof.
    intros Hws Hfr Hfresh Hr1 Hf1. unfold ws_ok in Hws. apply andb_prop in Hws as [Hw1 Hw2].
    assert (Hlv : ws_lv ws = true).
    { apply forallb_forall. intros x Hx. rewrite (proj1 (forallb_forall _ _) Hw2 x Hx). reflexivity. }
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la' & fl' & gol & gmo & sdp & gdi & rs0 & fs0 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite Hf in S3. injection S3 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr0. rewrite Hr in Hr0. injection Hr0 as <-.
    pose proof (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C) as Hf0. rewrite Hfr in Hf0. injection Hf0 as <-.
    pose proof (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) as Hnd.
    eapply pobjc_core; try eassumption.
    all: try (destruct (proj1 (proj2 (proj2 (proj2 Hsp)))) as (t & Lt & It & T1 & T2 & _); exact (ex_intro _ t (conj Lt (conj It (conj T1 T2))))).
    all: try exact (fun _ => match Hav with or_introl A => or_introl A | or_intror B => or_intror (or_introl B) end).
    - intros gmo' S5' L. rewrite S5 in S5'. injection S5' as <-.
      destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _). rewrite Lg in L.
      assert (Hpl' : pool <> la) by exact (Hpl lp pool la Hp Hl).
      pose proof (proj1 (ObjRing.rings_iff pool g la rs Hpl') Hr) as (_ & Henc).
      destruct (Henc 0%nat ltac:(unfold OW.NLIST; lia)) as (_ & Hch & _).
      pose proof (ObjRing.chain_range pool g _ _ _ Hch km Hkm) as Rkm.
      apply (SpawnOw.old_ne rs fs k Hnd km (SpawnOw.in_nth_concat rs 0%nat km Hkm)).
      exact (OW.slot_v_inj pool km k Rkm Hk (SpawnOw.some_inj _ _ L)).
    - exact (SpawnOw.free_used G pool la fl gol gmo sdp gdi bm g rs (k :: fs) k C (or_introl eq_refl) Hk).
    - exists pool, la, fl, gol, gmo, sdp, gdi, (ObjRing.upd rs i (nth i rs [] ++ [k])), fs.
      do 7 (split; [ assumption | ]).
      exact (ow_pop Hw1 g g1 rs k fs i c bsc gol gmo sdp gdi NB U S4 S5 S6 C Hk Hi Hc Hbsc
               Hfresh Hr1 Hf1 Hg1 Hsp).
    - eapply lvl1; try eassumption. eapply aud1; eassumption.
  Qed.

  (* THE LEMMA WITH THE POOL FULL: ring 12's head k is unloaded (gm is the
     world between), then handed out.  Nothing is asked of the slot: the
     victim lemmas of FullPool give it from obj_w. *)
  Theorem evict_pobjc : ws_ok1 ws = true -> ws_lv ws = true -> aud_w G g1 ->
    forall gm l, OW.free_list g pool fl = Some [] -> nth 12%nat rs [] = k :: l ->
    Mem.nextblock gm = Mem.nextblock g ->
    Mem.unchanged_on (fun b z => UnloadSharp.USK pool la fl bpg (CapAudio.ak lp UnloadObj.ws_u) k b z /\ ~ rgb lp ws b) g gm ->
    (forall b, ~ rgb lp ws b -> ~ LsContract.gblk G UnloadObj.ws_u b) ->
    Mem.unchanged_on (KWs k) gm g1 ->
    OW.rings gm pool la = Some (ObjRing.upd rs 12 l) -> OW.free_list gm pool fl = Some [k] -> OW.gfx_ok G pool gm ->
    Mem.load Mint16signed gm pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint Int.zero) ->
    OW.rings g1 pool la = Some (ObjRing.upd (ObjRing.upd rs 12 l) i (nth i (ObjRing.upd rs 12 l) [] ++ [k])) ->
    OW.free_list g1 pool fl = Some [] ->
    Pobjc g1.
  Proof.
    intros Hw1 Hlv Hau gm l Hfr E12 NBm UA Hsnd UB Rm Fm Gm Zm Hr1 Hf1.
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la' & fl' & gol & gmo & sdp & gdi & rs0 & fs0 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite Hf in S3. injection S3 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr0. rewrite Hr in Hr0. injection Hr0 as <-.
    pose proof (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C) as Hf0. rewrite Hfr in Hf0. injection Hf0 as <-.
    assert (Npl : pool <> la) by exact (Hpl lp pool la Hp Hl).
    assert (Npb : pool <> bpg) by exact (Hpb lp pool bpg Hp Hb).
    assert (Npf : pool <> fl) by exact (Hpf lp pool fl Hp Hf).
    assert (V : OW.script12_ok G pool g k)
      by (apply (OW.ow_dry12 _ _ _ _ _ _ _ _ _ _ _ _ C); rewrite E12; left; reflexivity).
    assert (UAw : Mem.unchanged_on (KWs k) g gm).
    { apply (Mem.unchanged_on_implies _ _ _ _ UA). intros b z ((A1 & A2) & A3 & A4) _.
      split; [ | exact A4 ]. split; [ | split; [ exact A1 | split; [ exact A2 | ] ] ].
      - destruct A3 as [A3 | A3]; [ left; exact A3 | right ]. intros d n Hin.
        unfold UnloadSharp.UWL, UnloadSharp.W1L, UnloadSharp.W2L in Hin. cbn [app In] in Hin. unfold OW.OSZ in *.
        repeat (destruct Hin as [E | Hin]; [ injection E as <- <-; lia | ]). destruct Hin.
      - exact (Hsnd b A4). }
    (* every slot's cells from 104 on, the victim's too *)
    assert (Npw : ~ rgb lp ws pool).
    { intros (id & Hin & Hs). assert (E : id = OLP._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption). subst id.
      pose proof (ws_and ws Hw1 _ Hin) as (_ & A3 & _). exact (notin_ne _ _ A3 OLP._gObjectPool ltac:(cbn; auto) eq_refl). }
    assert (Ku : UnloadOw.KPu pool k g gm).
    { intros ch j off H1 H2 H3.
      apply (Mem.load_unchanged_on_1 _ _ _ ch pool _ UA);
        [ destruct HP as ((_ & _ & HM) & _);
          exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) (mwf_real_nextbound lp bm bc oc0 SafeB g HM)) | ].
      intros z' Hz'. unfold OW.OSZ in *. split; [ | exact Npw ].
      split; [ right | split; [ | split ] ].
      - intros d n Hin. unfold UnloadSharp.UWL, UnloadSharp.W1L, UnloadSharp.W2L in Hin. cbn [app In] in Hin. unfold OW.OSZ in *.
        destruct (Z.eq_dec j k) as [-> | Ne].
        + repeat (destruct Hin as [E | Hin]; [ injection E as <- <-; lia | ]). destruct Hin.
        + repeat (destruct Hin as [E | Hin]; [ injection E as <- <-; lia | ]). destruct Hin.
      - intros [(_ & j' & _ & Hj) | (E & _)]; [ | exact (Npb E) ].
        unfold ObjWorld.G_PREV, ObjWorld.G_CHILD, OW.OSZ in Hj. lia.
      - intros [(_ & j' & _ & Hj) | [E | E]]; [ | exact (Npl E) | exact (Npf E) ].
        unfold ObjWorld.O_NEXT, ObjWorld.O_PREV, OW.OSZ in Hj. lia.
      - exact (Hsnd pool Npw). }
    assert (Cm : OW.ow_core G pool la fl gol gmo sdp gdi bm gm (ObjRing.upd rs 12 l) [k]).
    { apply (UnloadOw.obj_w_unload G bm pool la fl gol gmo sdp gdi g gm rs [] 12 [] k l Hp Hl Hf S4 S5 S6 S7 C
               ltac:(unfold OW.NLIST; lia) E12
               (FullPool.victim_not_key G bm pool la fl gol gmo sdp gdi g rs [] C k V Hk) Rm Fm Gm Zm).
      - intros id b Hin Hn Hs. eapply Kow with (k := k); eassumption.
      - eapply LDy with (k := k); eassumption.
      - intros z _. eapply LBM with (k := k); eassumption.
      - eapply Kscr with (k := k); eassumption.
      - exact Ku.
      - intros j Hj. eapply L24 with (k := k); eassumption.
      - intros j Nj. unfold OW.O_SCALEY. eapply LP with (k := k); try eassumption; [ lia | unfold OW.OSZ; cbn [size_chunk]; lia | right; left; cbn [size_chunk]; lia ]. }
    assert (Hcm : SpawnOw.child_at G pool gm g1 k c i).
    { apply (SpawnOw.child_at_ext G pool g g1); [ | reflexivity | exact Hc ]. intros j Hj Nj.
      apply (Ku Mint32 j OW.O_CMD); [ | | left; exact Nj ]; unfold OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia. }
    assert (Vm : OW.script12_ok G pool gm k).
    { destruct V as (id & b & o & Hin & Hs & L). exists id, b, o. split; [ exact Hin | split; [ exact Hs | ] ].
      rewrite (Ku Mint32 k OW.O_CMD); [ exact L | | | right; right; right ]; unfold OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia. }
    eapply pobjc_core; try eassumption.
    all: try (destruct (proj1 (proj2 (proj2 (proj2 Hsp)))) as (t & Lt & It & T1 & T2 & _); exact (ex_intro _ t (conj Lt (conj It (conj T1 T2))))).
    all: try exact (fun _ => match Hav with or_introl A => or_introl A | or_intror B => or_intror (or_introl B) end).
    - intros gmo' S5'. rewrite S5 in S5'. injection S5' as <-.
      exact (FullPool.victim_mario G bm pool la fl gol gmo sdp gdi g rs [] C k V Hk).
    - exact (FullPool.victim_used G bm pool la fl gol gmo sdp gdi g rs [] C k V Hk).
    - exists pool, la, fl, gol, gmo, sdp, gdi, (ObjRing.upd (ObjRing.upd rs 12 l) i (nth i (ObjRing.upd rs 12 l) [] ++ [k])), [].
      do 7 (split; [ assumption | ]).
      refine (ow_pop Hw1 gm g1 _ k [] i c bsc gol gmo sdp gdi (eq_trans NB (eq_sym NBm)) UB S4 S5 S6 Cm Hk Hi Hcm Hbsc
               (FullPool.victim_surf G bm pool la fl gol gmo sdp gdi gm _ [k] Cm k Vm Hk) Hr1 Hf1 Hg1 Hsp).
    - eapply lvl1; eassumption.
  Qed.
End TWO.
