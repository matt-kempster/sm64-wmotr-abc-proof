(* SpawnSg.v (unwired: for the drawing walk) -- spawn_object_at_origin with a loaded model id keeps SlotGfx.SG, over every slot: the one *)
(* handed out (free, or list 12's head), the tracked ones, and those of list 12 and the free list that stay where they are.                *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Proofs Require Import SymbolicLinking LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjCreate ObjMake ObjOrigin FullPool UnloadObj LsContract AudioInv ObjRing SpawnWalk SpawnShc.
From SM64.Proofs.WMotRRequiresA.Unwired Require ModelIds PrevNull SetMdl SlotGfx.
From SM64.Generated Require object_list_processor area object_helpers.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 60.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module SX := SlotGfx.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables pool la fl bpg gol ln tb : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Sn : Genv.find_symbol G SX.LGN = Some ln.
Hypothesis St : Genv.find_symbol G SX.LGT = Some tb.
Definition KG : list ident := [SX.LGN; SX.LGT; OLP._gMarioObject].
Lemma kg_chk : forallb (fun id => negb (existsb (Pos.eqb id) [OLP._gObjectPool; OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode])
  && negb (existsb (Pos.eqb id) UnloadObj.ws_u)) KG = true.
Proof. vm_compute. reflexivity. Qed.
Theorem origin_sg : forall m rs fs pv ua z bs o w t m' vr,
  (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) ->
  OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some fs -> NoDup (concat rs ++ fs) ->
  OW.gfx_ok G pool m -> Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero) ->
  Mem.load Mint32 m bs (Ptrofs.unsigned o) = Some (Vint w) ->
  ObjMake.bhv_list w < 13 -> ObjMake.bhv_list w <> 4 -> ObjMake.bhv_list w <> 5 -> ObjMake.bhv_list w <> 10 ->
  (fs = [] -> AudioInv.AudioInv G m /\ Ple (Genv.genv_next G) (Mem.nextblock m)) ->
  (forall gmo k, Genv.find_symbol G OLP._gMarioObject = Some gmo -> 0 <= k < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k) -> exists i, (i < 12)%nat /\ In k (nth i rs [])) ->
  In z ModelIds.LOADED ->
  eval_funcall function_entry2 G m (Internal object_helpers.f_spawn_object_at_origin) [pv; ua; Vint (Int.repr z); Vptr bs o] t m' vr ->
  SX.SG G m -> SX.SG G m'.
Proof.
  intros m rs fs pv ua z bs o w t m' vr Vg L1 L2 L3 Gf Go Lw W13 W4 W5 W10 HA HM Iz Hev [T C Sh P].
  destruct (ObjOrigin.origin_real lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ _ bs o w _ _ _ L1 L2 L3 Gf Go Lw W13 W4 W5 W10 HA Hev)
    as (m1 & rs1 & k & fs' & Tk & Hk & Ev & _ & _ & _ & U & _).
  pose proof (FullPool.took_unch lp pool la fl bpg _ _ _ _ _ _ _ Tk) as U1.
  assert (Np : pool <> bpg /\ pool <> la /\ pool <> fl).
  { split; [ | split ]; intros E; subst; [ pose proof (Genv.genv_vars_inj G _ _ Hp Hb) as X | pose proof (Genv.genv_vars_inj G _ _ Hp Hl) as X | pose proof (Genv.genv_vars_inj G _ _ Hp Hf) as X ]; vm_compute in X; discriminate X. }
  destruct Np as (N1 & N2 & N3).
  assert (UP : forall Q : block -> Z -> Prop, (forall b0 i, Q b0 i -> ObjAlloc.AKEEP pool la fl bpg b0 i /\ ObjCreate.KP pool (k * OW.OSZ) b0 i /\ ~ LsContract.gblk G UnloadObj.ws_u b0) -> Mem.unchanged_on Q m m').
  { intros Q QA. apply (Mem.unchanged_on_trans _ _ m1).
    - exact (Mem.unchanged_on_implies _ _ _ _ U1 (fun x i Hz _ => QA x i Hz)).
    - exact (Mem.unchanged_on_implies _ _ _ _ U (fun x i Hz _ => conj (proj1 (QA x i Hz)) (proj1 (proj2 (QA x i Hz))))). }
  assert (KC : forall j d, 0 <= j < OW.NSLOT -> d = 16 \/ (j <> k /\ (d = 20 \/ d = 108)) -> SX.same m m' pool (j * OW.OSZ + d)).
  { intros j d Hj D. refine (Mem.load_unchanged_on_1 (fun b0 i => b0 = pool /\ j * OW.OSZ + d <= i < j * OW.OSZ + d + 4) _ _ _ _ _ (UP _ _) (Vg _ _ Hp) _).
    - intros b0 i (-> & Hi). change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *. split; [ split | split ].
      + intros [(_ & j' & Hj' & K) | (K & _)]; [ | exact (N1 K) ]. change OW.OSZ with 608 in K. unfold OW.G_PREV, OW.G_CHILD in K. lia.
      + intros [(_ & j' & Hj' & K) | [K | K]]; [ | exact (N2 K) | exact (N3 K) ]. change OW.OSZ with 608 in K. unfold OW.O_NEXT, OW.O_PREV in K. lia.
      + unfold ObjCreate.KP. change OW.OSZ with 608. right. destruct (Z.eq_dec j k) as [-> | Nj]; [ | lia ]. destruct D as [-> | (X & _)]; [ lia | destruct (X eq_refl) ].
      + apply (UnloadObj.gblk_not G _ _ _ Hp). vm_compute. reflexivity.
    - intros i Hi. cbn [size_chunk] in Hi. auto. }
  assert (KGl : forall id b i, In id KG -> Genv.find_symbol G id = Some b -> SX.same m m' b i).
  { intros id b i I S. pose proof (proj1 (forallb_forall _ _) kg_chk id I) as X. cbv beta in X. apply andb_prop in X as (X1 & X2). apply negb_true_iff in X1, X2.
    assert (Ne : forall g b', In g [OLP._gObjectPool; OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode] -> Genv.find_symbol G g = Some b' -> b <> b').
    { intros g b' Ig Sg ->. pose proof (Genv.genv_vars_inj G _ _ S Sg) as E. subst g.
      assert (Y : existsb (Pos.eqb id) [OLP._gObjectPool; OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode] = true) by (apply existsb_exists; exists id; split; [ exact Ig | apply Pos.eqb_refl ]).
      rewrite Y in X1. discriminate X1. }
    pose proof (Ne _ _ (or_introl eq_refl) Hp) as A1. pose proof (Ne _ _ (or_intror (or_introl eq_refl)) Hl) as A2.
    pose proof (Ne _ _ (or_intror (or_intror (or_introl eq_refl))) Hf) as A3. pose proof (Ne _ _ (or_intror (or_intror (or_intror (or_introl eq_refl)))) Hb) as A4.
    refine (Mem.load_unchanged_on_1 (fun b0 _ => b0 = b) _ _ _ _ _ (UP _ _) (Vg _ _ S) (fun _ _ => eq_refl)).
    intros b0 j ->. split; [ split | split ].
    - intros [(K & _) | (K & _)]; [ exact (A1 K) | exact (A4 K) ].
    - intros [(K & _) | [K | K]]; [ exact (A1 K) | exact (A2 K) | exact (A3 K) ].
    - left. exact A1.
    - exact (UnloadObj.gblk_not G _ _ _ S X2). }
  assert (KT : forall tb0 y, Genv.find_symbol G SX.LGT = Some tb0 -> In y ModelIds.LOADED -> SX.same m m' tb0 (4 * y)) by (intros tb0 y S _; exact (KGl _ _ _ (or_intror (or_introl eq_refl)) S)).
  constructor.
  - intros b tb0 S1 S2. rewrite (KGl _ b 0 (or_introl eq_refl) S1). exact (T b tb0 S1 S2).
  - intros pool0 j S Hj. rewrite Hp in S. injection S as <-. rewrite (KC j 16 Hj (or_introl eq_refl)). exact (C pool j Hp Hj).
  - intros pool0 j S Hj. rewrite Hp in S. injection S as <-. destruct (Z.eq_dec j k) as [-> | Nj].
    + destruct (SpawnShc.origin_shc lp H12 pool ln tb k m pv ua (Int.repr z) (Vptr bs o) t m' Hp Sn St Vg Hk) as (v & A & B).
      * pose proof (SetMdl.loaded_rng z Iz). rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). exact H.
      * rewrite <- Ev. exact Hev.
      * rewrite (KGl _ ln 0 (or_introl eq_refl) Sn). exact (T ln tb Sn St).
      * exists v. split; [ exact A | right ]. exists tb, z. split; [ exact St | split; [ exact Iz | ] ].
        pose proof (SetMdl.loaded_rng z Iz). rewrite Int.unsigned_repr in B by (change Int.max_unsigned with 4294967295; lia). exact B.
    + destruct (Sh pool j Hp Hj) as (v & L & N). exists v. split; [ rewrite (KC j 20 Hj (or_intror (conj Nj (or_introl eq_refl)))); exact L | exact (SX.node_keep G m m' v KT N) ].
  - intros pool0 gmo j S1 S2 Hj E. rewrite Hp in S1. injection S1 as <-. rewrite (KGl _ gmo 0 (or_intror (or_intror (or_introl eq_refl))) S2) in E.
    destruct (HM gmo j S2 Hj E) as (i & Hi & I). pose proof (SpawnWalk.took_n lp pool la fl bpg m rs fs m1 rs1 k fs' L3 Tk i ltac:(lia)) as (Nk & _).
    change PrevNull.O_PREV with 108. rewrite (KC j 108 Hj). { exact (P pool gmo j Hp S2 Hj E). } right. split; [ intros ->; exact (Nk I) | auto ].
Qed.
End S.
