(* ====================================================================== *)
(* SpawnOw (GOAL 2 objects, 2026-12-24): the object world across a SPAWN  *)
(* -- one fresh slot k moved from the head of the free list to the tail   *)
(* of ring i.                                                             *)
(*                                                                        *)
(* obj_w_spawn: from ow_core at m with rings rs and free list k :: fs,    *)
(* the memory after a spawn (ObjCreate.alloc_real's shape: ring i gains k *)
(* at its tail, the free list loses it, the graph shape) satisfies ow_core *)
(* with rings upd rs i (nth i rs [] ++ [k]) and free list fs, given       *)
(*   - the keep: obj_w's other globals, the dynamic blocks, Mario's cells, *)
(*     the scripts, and every OTHER slot's fields from 104 on;            *)
(*   - spawned: slot k is a just-created object of script c with a pool    *)
(*     slot parent (what ObjCreate.facts of create_object say);            *)
(*   - child_at: c's class (child_cls, computed by vm at each spawn site); *)
(*   - no_surf_at: no listed surface of m names k.                         *)
(*                                                                        *)
(* no_surf_at is NOT a consequence of ow_core m: a free slot can still be  *)
(* named by a surface of a partition list (true in the game between an     *)
(* unload and the next clear_dynamic_surfaces); StepFree gives it.         *)
(* REPAIRED (2026-12-27): obj_w also admitted a free slot named by Mario's *)
(* usedObj in a pole / cannon action, or by red coin #2's parentObj.  The  *)
(* tie now says usedObj is listed (free_used), and no clause reads the     *)
(* coin's parent.                                                          *)
(* Reusable for every spawn site: the two script opcodes (28, 55) and the  *)
(* natives' spawns (native_res).                                           *)
(* ====================================================================== *)

From Coq Require Import ZArith List Lia Bool Permutation.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Clight ClightBigstep.
From SM64.Generated Require object_list_processor debug behavior_script surface_load area behavior_data macro_special_objects level_update.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing PollKeep ObjCensus FloorList BhvVM.
Import ListNotations.
Local Open Scope Z_scope.

Module OW := ObjWorld.

(* ---------------------------------------------------------------------- *)
(* 1. Lists: ring i gains k at its tail, the free list loses it.          *)
(* ---------------------------------------------------------------------- *)
Lemma concat_upd_perm : forall (rs : list (list Z)) i k, (i < List.length rs)%nat ->
  Permutation (concat (ObjRing.upd rs i (nth i rs [] ++ [k]))) (k :: concat rs).
Proof.
  induction rs as [|a l IH]; intros i k H; [ cbn in H; lia | ].
  destruct i as [|i]; cbn [ObjRing.upd nth concat].
  - rewrite <- app_assoc. cbn [app]. apply Permutation_sym, Permutation_middle.
  - cbn in H. specialize (IH i k ltac:(lia)).
    apply (Permutation_trans (Permutation_app_head a IH)). apply Permutation_sym, Permutation_middle.
Qed.

Section LISTS.
  Variables (rs : list (list Z)) (fs : list Z) (i : nat) (k : Z).
  Hypothesis Hlen : (i < List.length rs)%nat.
  Notation rs' := (ObjRing.upd rs i (nth i rs [] ++ [k])).

  Lemma perm_rs : Permutation (concat rs' ++ fs) (concat rs ++ k :: fs).
  Proof.
    apply (Permutation_trans (Permutation_app_tail fs (concat_upd_perm rs i k Hlen))). cbn [app]. apply Permutation_middle.
  Qed.

  Lemma in_new : forall j, In j (concat rs') <-> j = k \/ In j (concat rs).
  Proof.
    intros j. split; intros H.
    - apply (Permutation_in _ (concat_upd_perm rs i k Hlen)) in H as [E | H]; [ left; symmetry; exact E | right; exact H ].
    - apply (Permutation_in _ (Permutation_sym (concat_upd_perm rs i k Hlen))). destruct H as [-> | H]; [ left; reflexivity | right; exact H ].
  Qed.

  Lemma in_nth_new : forall i' j, In j (nth i' rs' []) -> (i' = i /\ j = k) \/ In j (nth i' rs []).
  Proof.
    intros i' j H. destruct (Nat.eq_dec i' i) as [-> | Ne].
    - rewrite ObjRing.upd_nth_eq in H by exact Hlen.
      apply in_app_or in H as [H | [E | []]]; [ right; exact H | left; auto ].
    - rewrite ObjRing.upd_nth_ne in H by exact Ne. right. exact H.
  Qed.

  Lemma in_nth_old : forall i' j, In j (nth i' rs []) -> In j (nth i' rs' []).
  Proof.
    intros i' j H. destruct (Nat.eq_dec i' i) as [-> | Ne].
    - rewrite ObjRing.upd_nth_eq by exact Hlen. apply in_or_app. left. exact H.
    - rewrite ObjRing.upd_nth_ne by exact Ne. exact H.
  Qed.

  Lemma old_ne : NoDup (concat rs ++ k :: fs) -> forall j, In j (concat rs) -> j <> k.
  Proof.
    intros Hnd j Hj ->. apply NoDup_remove_2 in Hnd. apply Hnd. apply in_or_app. left. exact Hj.
  Qed.
  Lemma free_ne : NoDup (concat rs ++ k :: fs) -> forall j, In j fs -> j <> k.
  Proof.
    intros Hnd j Hj ->. apply NoDup_remove_2 in Hnd. apply Hnd. apply in_or_app. right. exact Hj.
  Qed.
End LISTS.

Lemma in_nth_concat : forall (rs : list (list Z)) i j, In j (nth i rs []) -> In j (concat rs).
Proof.
  intros rs i j Hj. apply in_concat. exists (nth i rs []). split; [ | exact Hj ].
  destruct (Nat.lt_ge_cases i (List.length rs)) as [Hlt | Hge]; [ apply nth_In; exact Hlt | ].
  rewrite nth_overflow in Hj by exact Hge. destruct Hj.
Qed.

Lemma filter_perm_len : forall (A : Type) (p : A -> bool) l l', Permutation l l' ->
  List.length (filter p l) = List.length (filter p l').
Proof.
  intros A p l l' H. induction H as [| x l l' _ IH | x y l | l l' l'' _ IH1 _ IH2]; cbn [filter].
  - reflexivity.
  - destruct (p x); cbn [List.length]; congruence.
  - destruct (p x), (p y); reflexivity.
  - congruence.
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. A slot whose fields from 104 on are kept.                            *)
(* ---------------------------------------------------------------------- *)
Ltac ks := unfold OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.O_PARENT, OW.O_COLL, OW.O_NCOLL, OW.O_COLLS,
    OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, RAW_OFF in *;
    cbn [size_chunk] in *; lia.

(* membership in a closed list, by position (never auto: it searches the context) *)
Ltac inl := solve [ repeat (first [ left; reflexivity | right ]) ].

Lemma mz1 : forall z, In z [120; 124; 128; 132] -> In z [120; 124; 128; 132; 96; 100; 104; 12].
Proof. intros z H. cbn [In] in H |- *. tauto. Qed.
Lemma mz2 : forall z, In z OW.MSURF -> In z [120; 124; 128; 132; 96; 100; 104; 12].
Proof. intros z H. unfold OW.MSURF, WALL_OFF, CEIL_OFF, FLOOR_OFF in H. cbn [In] in H |- *. tauto. Qed.

Lemma some_inj : forall (a b : val), Some a = Some b -> a = b.
Proof. intros a b E. injection E as E. exact E. Qed.

Section J.
    Variables (ge : genv) (pool : block) (m m' : mem) (j : Z).
    Hypothesis SKj : forall ch off, 104 <= off -> off + size_chunk ch <= OW.OSZ ->
      Mem.load ch m' pool (j * OW.OSZ + off) = Mem.load ch m pool (j * OW.OSZ + off).

    Lemma ld32_SKj : forall off, 104 <= off -> off + 4 <= OW.OSZ ->
      OW.ld32 m' pool (j * OW.OSZ + off) = OW.ld32 m pool (j * OW.OSZ + off).
    Proof. intros off H1 H2. unfold OW.ld32. rewrite !OW.CM.load_eq. apply SKj; [ exact H1 | exact H2 ]. Qed.

    Lemma is_bhv_u : forall id, OW.is_bhv ge pool m j id -> OW.is_bhv ge pool m' j id.
    Proof. intros id (b & Hs & L). exists b. rewrite SKj by ks. exact (conj Hs L). Qed.
    Lemma is_bhv_u' : forall id, OW.is_bhv ge pool m' j id -> OW.is_bhv ge pool m j id.
    Proof. intros id (b & Hs & L). exists b. rewrite SKj in L by ks. exact (conj Hs L). Qed.
    Lemma script_u : OW.script_ok ge pool m j -> OW.script_ok ge pool m' j.
    Proof. intros (id & b & o & Hin & Hs & L). exists id, b, o. rewrite SKj by ks. exact (conj Hin (conj Hs L)). Qed.
    Lemma script12_u : OW.script12_ok ge pool m j -> OW.script12_ok ge pool m' j.
    Proof. intros (id & b & o & Hin & Hs & L). exists id, b, o. rewrite SKj by ks. exact (conj Hin (conj Hs L)). Qed.

    Lemma vm_at_u : forall st, In st BhvVM.vm_tab -> OW.vm_at ge pool m j st -> OW.vm_at ge pool m' j st.
    Proof.
      intros st Hin ((b & Hs & L1) & L2 & F).
      pose proof (PollKeep.vm_depth st Hin) as Dp.
      split; [ exists b; rewrite SKj by ks; exact (conj Hs L1) | split ].
      - rewrite SKj by ks. exact L2.
      - intros n f Hn. pose proof (F n f Hn) as Fn.
        assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
        unfold OW.stk_cell in *. rewrite <- Z.add_assoc in *.
        rewrite SKj by ks. exact Fn.
    Qed.
    Lemma vm_u : OW.vm_ok ge pool m j -> OW.vm_ok ge pool m' j.
    Proof.
      intros H. apply OW.vm_ok_at in H as (st & Hin & V). apply OW.vm_ok_at.
      exists st. exact (conj Hin (vm_at_u st Hin V)).
    Qed.
    Lemma act_u : OW.act_ok ge pool m j -> OW.act_ok ge pool m' j.
    Proof.
      intros H bh t Hin Hb. destruct (H bh t Hin (is_bhv_u' bh Hb)) as (a & La & R).
      exists a. rewrite SKj by ks. exact (conj La R).
    Qed.
    Lemma red_u : OW.red_ok ge pool m j -> OW.red_ok ge pool m' j.
    Proof.
      intros (N & R). split.
      - intros Hb. exact (N (is_bhv_u' _ Hb)).
      - intros Hb. destruct (R (is_bhv_u' _ Hb)) as (c & Lc & Rc). exists c. rewrite SKj by ks. exact (conj Lc Rc).
    Qed.
    Lemma kind_u : OW.kind_ok pool m j -> OW.kind_ok pool m' j.
    Proof.
      intros (t & Lt & Hin & Hp & Hc & Hpx & Hcx).
      exists t.
      split; [ rewrite SKj by ks; exact Lt | split; [ exact Hin | split; [ | split; [ | split ] ] ] ].
      - intros E. destruct (Hp E) as (base & top & Hb & L1 & L2 & L3).
        exists base, top. rewrite !SKj by ks. exact (conj Hb (conj L1 (conj L2 L3))).
      - intros E. destruct (Hc E) as (y & Hy & L). exists y. rewrite SKj by ks. exact (conj Hy L).
      - intros E. destruct (Hpx E) as (x & z & base & top & Hb & L1 & L2 & L3).
        exists x, z, base, top. rewrite !SKj by ks. exact (conj Hb (conj L1 (conj L2 L3))).
      - intros E. destruct (Hcx E) as (x & z & y & dj & Hy & Hdj & L1 & L2 & L3).
        exists x, z, y, dj. rewrite !SKj by ks. exact (conj Hy (conj Hdj (conj L1 (conj L2 L3)))).
    Qed.
    Lemma runs_u : forall id, OW.runs ge pool m' j id = OW.runs ge pool m j id.
    Proof. intros id. unfold OW.runs. rewrite (ld32_SKj) by ks. reflexivity. Qed.
    Lemma sdyn_u : OW.sdyn ge pool m' j = OW.sdyn ge pool m j.
    Proof. unfold OW.sdyn. rewrite !runs_u. reflexivity. Qed.
    Lemma coll_set_u : OW.coll_set ge pool m j -> OW.coll_set ge pool m' j.
    Proof. apply (OW.coll_set_ext ge pool m m' j); apply SKj; ks. Qed.
    Lemma is_bhv_b_u : forall id, OW.is_bhv_b ge pool m' id j = OW.is_bhv_b ge pool m id j.
    Proof. intros id. unfold OW.is_bhv_b. rewrite (ld32_SKj) by ks. reflexivity. Qed.

    Lemma sp_vm_u : OW.sp_vm ge pool m j -> OW.sp_vm ge pool m' j.
    Proof. intros (st & Hin & Hsp & V). exists st. exact (conj Hin (conj Hsp (vm_at_u st Hin V))). Qed.
    Lemma angv_u : forall a, In a OW.ANGV ->
      Mem.load Mint32 m' pool (j * OW.OSZ + RAW_OFF + 4 * a) = Mem.load Mint32 m pool (j * OW.OSZ + RAW_OFF + 4 * a).
    Proof.
      intros a Ha. rewrite <- Z.add_assoc.
      apply SKj; unfold OW.OSZ, RAW_OFF; cbn [size_chunk];
        unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; lia.
    Qed.
End J.

(* ---------------------------------------------------------------------- *)
(* 3. The spawn's hypotheses.                                              *)
(* ---------------------------------------------------------------------- *)
Definition unl_gids : list ident :=
  [object_list_processor._gObjectPool; object_list_processor._gObjectListArray;
   object_list_processor._gFreeObjectList; area._gObjParentGraphNode].

(* the scripts an obj_w clause pins: none of them may be the child; only
   bhvCoinFormationSpawn may, of a parent fix_at allows (child_at) *)
Definition pins1 : list ident :=
  [behavior_data._bhvStarSpawnCoordinates; OW.HSTARS; OW.BOXS; OW.LIDS; OW.MARIOS; OW.REDS;
   OW.CANS; OW.POLES; behavior_data._bhvJumpingBox;
   (* 2026-12-28 (P14, P15): Mario's, the box's and the pole spawner's turns spawn these *)
   behavior_data._bhv1UpWalking; behavior_data._bhvWingCap; behavior_data._bhvHidden1UpInPole; OW.H1SP; OW.WSPL].
Definition pinned_scripts : list ident := OW.COINFS :: pins1.
Lemma sink_pinned : forall s, In s OW.sink_ids -> In s pins1.
Proof. intros s H. do 9 right. exact H. Qed.

(* FLG's scripts are among them *)
Lemma flg_pinned : forall s, In s OW.flg_ids -> In s pins1.
Proof.
  intros s [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | H]]]]]]]].
  - do 5 right. left. reflexivity.
  - do 1 right. left. reflexivity.
  - do 7 right. left. reflexivity.
  - do 6 right. left. reflexivity.
  - do 3 right. left. reflexivity.
  - do 4 right. left. reflexivity.
  - do 2 right. left. reflexivity.
  - do 8 right. left. reflexivity.
  - exact (sink_pinned s H).
Qed.

(* so are FIX's (by position: tauto compares the names) *)
Lemma fix_pinned : forall s, In s OW.fix_ids -> s = OW.COINFS \/ In s pins1.
Proof.
  intros s [<- | [<- | [<- | [<- | [<- | [<- | H]]]]]].
  - right. do 2 right. left. reflexivity.
  - right. do 3 right. left. reflexivity.
  - right. do 1 right. left. reflexivity.
  - left. reflexivity.
  - right. do 5 right. left. reflexivity.
  - right. do 6 right. left. reflexivity.
  - right. apply (in_app_or OW.sink_ids [OW.MARIOS]) in H as [H | [<- | []]]; [ exact (sink_pinned s H) | do 4 right; left; reflexivity ].
Qed.

(* the child's class: a live script at its first word, not pinned, in a
   ring other than the collision objects' 9 and 11, and a dry script when
   the ring is 12 *)
Definition child_cls (c : ident) (i : nat) : Prop :=
  In c OW.live_bhvs /\ In c OW.bhv_ids
  /\ (exists st, In st BhvVM.vm_tab /\ BhvVM.v_s st = c /\ BhvVM.v_i st = 0%nat /\ BhvVM.v_k st = [])
  /\ ~ In c pinned_scripts
  /\ i <> 9%nat /\ i <> 11%nat
  /\ (i = 12%nat -> In c ObjCensus.live12).
(* the same with bhvCoinFormationSpawn let in, if its parent at the end (m')
   is no slot that ran the star's or Mario's script before (m) *)
Definition child_at (ge : genv) (pool : block) (m m' : mem) (k : Z) (c : ident) (i : nat) : Prop :=
  (In c OW.live_bhvs /\ In c OW.bhv_ids
   /\ (exists st, In st BhvVM.vm_tab /\ BhvVM.v_s st = c /\ BhvVM.v_i st = 0%nat /\ BhvVM.v_k st = [])
   /\ ~ In c pins1
   /\ i <> 9%nat /\ i <> 11%nat
   /\ (i = 12%nat -> In c ObjCensus.live12))
  /\ (c = OW.COINFS -> forall j, 0 <= j < OW.NSLOT -> j <> k ->
        Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_PARENT) = Some (OW.slot_v pool j) ->
        OW.runs ge pool m j OW.HSTARS = false /\ OW.runs ge pool m j OW.MARIOS = false).
Lemma child_at_cls : forall ge pool m m' k c i, child_cls c i -> child_at ge pool m m' k c i.
Proof.
  intros ge pool m m' k c i (A & B & C & D & E). split.
  - exact (conj A (conj B (conj C (conj (fun H => D (or_intror H)) E)))).
  - intros ->. exfalso. exact (D (or_introl eq_refl)).
Qed.
Lemma child_at_ext : forall ge pool m m' g g' k c i,
  (forall j, 0 <= j < OW.NSLOT -> j <> k ->
     Mem.load Mint32 g pool (j * OW.OSZ + OW.O_CMD) = Mem.load Mint32 m pool (j * OW.OSZ + OW.O_CMD)) ->
  Mem.load Mint32 g' pool (k * OW.OSZ + OW.O_PARENT) = Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_PARENT) ->
  child_at ge pool m m' k c i -> child_at ge pool g g' k c i.
Proof.
  intros ge pool m m' g g' k c i R P (A & B). split; [ exact A | ].
  intros Ec j Hj Nj L. rewrite P in L. specialize (B Ec j Hj Nj L).
  unfold OW.runs, OW.ld32 in *. rewrite !OW.CM.load_eq in *. rewrite (R j Hj Nj). exact B.
Qed.

(* the slot at the spawn site's END.  create_object leaves all of it; the
   site's later stores into the slot (the position / angle copy, scale,
   velocity, hitbox, behaviour parameters: every byte not named here) are
   free, and so is the interact type obj_set_hitbox stores, as long as it is
   a WMotR type other than POLE / CANNON_BASE / TEXT *)
Definition spawned (pool : block) (m : mem) (k : Z) (bsc : block) : Prop :=
  Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr bsc Ptrofs.zero)
  /\ Mem.load Mint32 m pool (k * OW.OSZ + OW.O_SIDX) = Some (Vint Int.zero)
  /\ Mem.load Mint32 m pool (k * OW.OSZ + OW.O_BHV) = Some (Vptr bsc Ptrofs.zero)
  /\ (exists t, Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t)
        /\ In (Int.unsigned t) wmotr_interact_types
        /\ Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE /\ Int.unsigned t <> INTERACT_TEXT)
  /\ Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_RTYPE) = Some (Vint Int.zero)
  /\ Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_NCOLL) = Some (Vint Int.zero)
  /\ OW.slot_node pool (Mem.load Mint32 m pool (k * OW.OSZ + OW.O_PARENT)).

(* the same with oBehavior any live script but the first nine of pins1: SinkTurn's stand-in *)
Definition pins9 : list ident :=
  [behavior_data._bhvStarSpawnCoordinates; OW.HSTARS; OW.BOXS; OW.LIDS; OW.MARIOS; OW.REDS;
   OW.CANS; OW.POLES; behavior_data._bhvJumpingBox].
Lemma pins91 : forall s, In s pins9 -> In s pins1.
Proof. intros s H. exact (in_or_app pins9 OW.sink_ids s (or_introl H)). Qed.
Definition bhv_child (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  exists id bh, In id OW.bhv_ids /\ ~ In id pins9 /\ Genv.find_symbol ge id = Some bh
    /\ Mem.load Mint32 m pool (k * OW.OSZ + OW.O_BHV) = Some (Vptr bh Ptrofs.zero).
Definition spawned_w (ge : genv) (pool : block) (m : mem) (k : Z) (bsc : block) : Prop :=
  Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr bsc Ptrofs.zero)
  /\ Mem.load Mint32 m pool (k * OW.OSZ + OW.O_SIDX) = Some (Vint Int.zero)
  /\ bhv_child ge pool m k
  /\ (exists t, Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t)
        /\ In (Int.unsigned t) wmotr_interact_types
        /\ Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE /\ Int.unsigned t <> INTERACT_TEXT)
  /\ Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_RTYPE) = Some (Vint Int.zero)
  /\ Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_NCOLL) = Some (Vint Int.zero)
  /\ OW.slot_node pool (Mem.load Mint32 m pool (k * OW.OSZ + OW.O_PARENT)).

Lemma spawned_weak : forall (ge : genv) pool m k c bsc, In c OW.bhv_ids -> ~ In c pins1 -> Genv.find_symbol ge c = Some bsc ->
  spawned pool m k bsc -> spawned_w ge pool m k bsc.
Proof.
  intros ge pool m k c bsc I N S (A & B & C & D). split; [ exact A | split; [ exact B | split; [ | exact D ] ] ].
  exists c, bsc. exact (conj I (conj (fun H => N (pins91 c H)) (conj S C))).
Qed.

(* no listed surface still names the free slot k *)
Definition no_surf_at (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  forall P no so id bp z hd l o,
    Ple (Genv.genv_next ge) P ->
    OW.gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m ->
    OW.gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m ->
    In id FloorList.part_ids -> Genv.find_symbol ge id = Some bp ->
    Mem.load Mint32 m bp z = Some hd -> OW.swalk P no m OW.SFUEL hd = Some l ->
    In (Vptr P o) l -> OW.in_sp so (Ptrofs.unsigned o) = true ->
    Mem.load Mint32 m P (Ptrofs.unsigned o + OW.S_OBJ) <> Some (OW.slot_v pool k).

(* a free slot is not the pole / cannon Mario is on: that one is listed
   (obj_w's tie, 2026-12-27) *)
Lemma free_used : forall ge pool la fl gol gmo sdp gdi bm m rs fs k,
  OW.ow_core ge pool la fl gol gmo sdp gdi bm m rs fs -> In k fs -> 0 <= k < OW.NSLOT ->
  forall a, Mem.load Mint32 m bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
    Mem.load Mint32 m bm USED_OFF <> Some (OW.slot_v pool k).
Proof.
  intros ge pool la fl gol gmo sdp gdi bm m rs fs k C Hf Hk a La Ha E.
  destruct (proj2 (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ C) a La Ha) as (j & Hj & Lj & _ & Ij & _).
  assert (Es : OW.slot_v pool k = OW.slot_v pool j) by congruence.
  pose proof (OW.slot_v_inj pool k j Hk Hj Es) as Ej. subst j.
  destruct (in_split _ _ Hf) as (f1 & f2 & Ef).
  pose proof (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) as Nd. rewrite Ef, app_assoc in Nd.
  apply NoDup_remove_2 in Nd. apply Nd. apply in_or_app. left. apply in_or_app. left. exact Ij.
Qed.

(* what a spawn asks of the free slot (the name BhvStep's rows use) *)
Definition fresh (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) (k : Z) : Prop :=
  no_surf_at ge pool m k.

(* the scripts are distinct symbols *)
Lemma runs_child : forall (ge : genv) pool m k c bsc id,
  Genv.find_symbol ge c = Some bsc ->
  Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr bsc Ptrofs.zero) ->
  id <> c -> OW.runs ge pool m k id = false.
Proof.
  intros ge pool m k c bsc id Hc L Ne. unfold OW.runs, OW.ld32. rewrite OW.CM.load_eq, L. unfold OW.sym_is.
  destruct (Genv.find_symbol ge id) as [b'|] eqn:E; [ | reflexivity ].
  destruct (Pos.eqb bsc b') eqn:Eb; [ | reflexivity ]. apply Pos.eqb_eq in Eb. subst b'.
  exfalso. exact (Ne (Genv.genv_vars_inj ge _ _ E Hc)).
Qed.

Lemma is_bhv_child : forall (ge : genv) pool m k c bsc id,
  Genv.find_symbol ge c = Some bsc ->
  Mem.load Mint32 m pool (k * OW.OSZ + OW.O_BHV) = Some (Vptr bsc Ptrofs.zero) ->
  OW.is_bhv ge pool m k id -> id = c.
Proof.
  intros ge pool m k c bsc id Hc L (b & Hs & L'). rewrite L in L'. injection L' as <-.
  exact (Genv.genv_vars_inj ge _ _ Hs Hc).
Qed.

Lemma is_bhv_b_child : forall (ge : genv) pool m k c bsc id,
  Genv.find_symbol ge c = Some bsc ->
  Mem.load Mint32 m pool (k * OW.OSZ + OW.O_BHV) = Some (Vptr bsc Ptrofs.zero) ->
  id <> c -> OW.is_bhv_b ge pool m id k = false.
Proof.
  intros ge pool m k c bsc id Hc L Ne. unfold OW.is_bhv_b, OW.ld32. rewrite OW.CM.load_eq, L.
  destruct (Genv.find_symbol ge id) as [b'|] eqn:E; [ | reflexivity ].
  unfold OW.veqb. destruct (Val.eq _ _) as [Ev | ]; [ | reflexivity ]. injection Ev as <-.
  exfalso. exact (Ne (Genv.genv_vars_inj ge _ _ E Hc)).
Qed.

Lemma pin_child : forall (ge : genv) pool m k c bsc,
  Genv.find_symbol ge c = Some bsc -> ~ In c pins1 -> spawned_w ge pool m k bsc ->
  OW.pin_at ge pool m k.
Proof.
  intros ge pool m k c bsc Hc Nc (L1 & _ & _ & (t0 & L4 & _ & T4 & T5 & T6) & _).
  assert (NR : forall id, In id pins1 -> OW.runs ge pool m k id = false).
  { intros id Hid. apply (runs_child ge pool m k c bsc id Hc L1). intros ->. exact (Nc Hid). }
  assert (Rc : OW.runs ge pool m k OW.CANS = false) by (apply NR; unfold pins1; cbn [In]; inl).
  assert (Rp : OW.runs ge pool m k OW.POLES = false) by (apply NR; unfold pins1; cbn [In]; inl).
  assert (Lc : OW.ld32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr bsc Ptrofs.zero))
    by (unfold OW.ld32; rewrite OW.CM.load_eq; exact L1).
  assert (Ncan : forall b, Genv.find_symbol ge OW.CANS = Some b -> b <> bsc).
  { intros b Hb ->. unfold OW.runs in Rc. rewrite Lc in Rc. unfold OW.sym_is in Rc. rewrite Hb, Pos.eqb_refl in Rc. discriminate Rc. }
  split; [ | split; [ | split; [ | split ] ] ].
  - intros t Lt. rewrite L4 in Lt. injection Lt as <-.
    split; [ | split; [ | split ] ]; intros H; [ exfalso; exact (T4 H) | exfalso; exact (T5 H) | | exfalso; exact (T6 H) ].
    rewrite Rc in H. discriminate H.
  - intros H. rewrite Rp in H. discriminate H.
  - intros b o Hb L. rewrite Lc in L. injection L as <- <-. exfalso. exact (Ncan _ Hb eq_refl).
  - intros b o Hb L. rewrite Lc in L. injection L as <- <-. exfalso. exact (Ncan _ Hb eq_refl).
  - unfold OW.tab_at. apply forallb_forall. intros r Hr. unfold OW.row_b.
    assert (Hin : In (OW.tr_s r) pins1).
    { destruct (OW.tab_rows r Hr) as [-> | (Hs & _)].
      - unfold pins1, OW.LID_ROW. cbn [In OW.tr_s]. inl.
      - unfold OW.tab_scripts in Hs. unfold pins1. cbn [In] in Hs |- *.
        destruct Hs as [<- | [<- | [<- | [<- | []]]]]; inl. }
    destruct (Genv.find_symbol ge (OW.tr_s r)) as [b|] eqn:E; [ | reflexivity ]. rewrite Lc.
    destruct (Pos.eqb bsc b) eqn:Eb; [ | reflexivity ]. apply Pos.eqb_eq in Eb. subst b.
    exfalso. apply Nc. rewrite (Genv.genv_vars_inj ge _ _ Hc E). exact Hin.
Qed.

(* ---------------------------------------------------------------------- *)
(* 4. THE LEMMA                                                            *)
(* ---------------------------------------------------------------------- *)
Theorem obj_w_spawn : forall (ge : genv) bm pool la fl gol gmo sdp gdi m m' rs k fs i c bsc,
  Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
  Genv.find_symbol ge object_list_processor._gObjectLists = Some gol ->
  Genv.find_symbol ge object_list_processor._gMarioObject = Some gmo ->
  Genv.find_symbol ge debug._sDebugPage = Some sdp ->
  OW.ow_core ge pool la fl gol gmo sdp gdi bm m rs (k :: fs) ->
  0 <= k < OW.NSLOT -> (i < OW.NLIST)%nat ->
  child_at ge pool m m' k c i -> Genv.find_symbol ge c = Some bsc -> no_surf_at ge pool m k ->
  OW.rings m' pool la = Some (ObjRing.upd rs i (nth i rs [] ++ [k])) ->
  OW.free_list m' pool fl = Some fs ->
  OW.gfx_ok ge pool m' ->
  spawned_w ge pool m' k bsc ->
  (* obj_w's other globals *)
  (forall id b, In id PollKeep.ow_ids -> existsb (Pos.eqb id) unl_gids = false -> Genv.find_symbol ge id = Some b ->
     forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  (* the dynamic blocks *)
  (forall b, Ple (Genv.genv_next ge) b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  (* Mario's cells *)
  (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
     Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
  (* the scripts *)
  (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ OW.BH3) -> Genv.find_symbol ge s = Some b ->
     forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  (* every other slot *)
  (forall j, j <> k -> forall ch off, 104 <= off -> off + size_chunk ch <= OW.OSZ ->
     Mem.load ch m' pool (j * OW.OSZ + off) = Mem.load ch m pool (j * OW.OSZ + off)) ->
  (* every slot's node type, k's too (ObjWorld.node24) *)
  (forall j, 0 <= j < OW.NSLOT ->
     Mem.load Mint16signed m' pool (j * OW.OSZ + 0) = Mem.load Mint16signed m pool (j * OW.OSZ + 0)) ->
  (* FIX (2026-12-28): the other slots' scale (@48) *)
  (forall j, j <> k -> Mem.load Mfloat32 m' pool (j * OW.OSZ + OW.O_SCALEY) = Mem.load Mfloat32 m pool (j * OW.OSZ + OW.O_SCALEY)) ->
  OW.ow_core ge pool la fl gol gmo sdp gdi bm m' (ObjRing.upd rs i (nth i rs [] ++ [k])) fs.
Proof.
  intros ge bm pool la fl gol gmo sdp gdi m m' rs k fs i c bsc S1 S2 S4 S5 S6 C Rk Hi
    ((Clive & Cbhv & (st0 & Hst0 & Es0 & Ei0 & Ek0) & Nc & N9 & N11 & C12) & Cpc) Hbsc Fsurf R' F' G' Sp
    K KN Kbm KSc SK K24 KRs.
  destruct C as [Cg Cr Cf Cp Cfo Cm Cs Ca Crd Cdb Cst Co Cd12 Cct Cvm Csp Cso Cco Cctr Cter Cscr Cmact Cresp Cgfx Cmsurf Cpar
                 Cmvm Canim Ccls Cdp Cnco Cmco Ctie Cpin Cc2 Cbh Cmc Cfl Cn24 Cpca Cfix].
  pose proof Sp as (Lcmd & Lsx & (cb & bcb & Icb & Ncb & Hcb & Lbh) & (tk & Lit & Itk & Tk1 & Tk2 & _) & Lrt & Lnc & Lpar).
  assert (Hpl : pool <> la).
  { intros E. subst la. refine (Genv.global_addresses_distinct ge _ S1 S2 eq_refl). vm_compute. discriminate. }
  pose proof (proj1 (ObjRing.rings_iff pool m la rs Hpl) Cr) as (Hlen & Henc).
  assert (Hlen' : (i < List.length rs)%nat) by (rewrite Hlen; exact Hi).
  set (rs' := ObjRing.upd rs i (nth i rs [] ++ [k])) in *.
  destruct Cp as (Hnd & Hcard).
  pose proof (old_ne rs fs k Hnd) as Nn.
  pose proof (free_ne rs fs k Hnd) as Nf.
  pose proof (in_new rs i k Hlen') as Inw.
  pose proof (in_nth_new rs i k Hlen') as Inth.
  pose proof (in_nth_old rs i k Hlen') as Inth0.
  (* the child runs no pinned script and has no pinned oBehavior *)
  assert (NR : forall id, In id pins1 -> OW.runs ge pool m' k id = false).
  { intros id Hid. apply (runs_child ge pool m' k c bsc id Hbsc Lcmd). intros ->. exact (Nc Hid). }
  assert (NB : forall id, In id pins9 -> ~ OW.is_bhv ge pool m' k id).
  { intros id Hid Hb. rewrite (is_bhv_child ge pool m' k cb bcb id Hcb Lbh Hb) in Hid. exact (Ncb Hid). }
  assert (NBb : forall id, In id pins9 -> OW.is_bhv_b ge pool m' id k = false).
  { intros id Hid. apply (is_bhv_b_child ge pool m' k cb bcb id Hcb Lbh). intros ->. exact (Ncb Hid). }
  assert (KG : forall id, In id PollKeep.ow_ids -> existsb (Pos.eqb id) unl_gids = false ->
             forall b, Genv.find_symbol ge id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z)
    by (intros id Hin Hn b Hs; exact (K id b Hin Hn Hs)).
  assert (Kg := K object_list_processor._gObjectLists gol ltac:(unfold PollKeep.ow_ids; cbn [In]; inl) ltac:(vm_compute; reflexivity) S4).
  assert (Km := K object_list_processor._gMarioObject gmo ltac:(unfold PollKeep.ow_ids; cbn [In]; inl) ltac:(vm_compute; reflexivity) S5).
  assert (Ks := K debug._sDebugPage sdp ltac:(unfold PollKeep.ow_ids; cbn [In]; inl) ltac:(vm_compute; reflexivity) S6).
  destruct Cm as (km & Hkm & Lg & Lb & Kd').
  assert (Rkm : 0 <= km < OW.NSLOT).
  { destruct (Henc 0%nat ltac:(unfold OW.NLIST; lia)) as (_ & Hc & _).
    exact (ObjRing.chain_range pool m _ _ _ Hc km Hkm). }
  assert (Nkm : km <> k) by (exact (Nn km (in_nth_concat rs 0 km Hkm))).
  (* the child's VM state: its script's first word, empty stack *)
  assert (Vk : OW.vm_at ge pool m' k st0).
  { split; [ exists bsc; rewrite Es0, Ei0; split; [ exact Hbsc | exact Lcmd ] | split ].
    - rewrite Ek0. exact Lsx.
    - intros n f Hn. rewrite Ek0 in Hn. destruct n; discriminate Hn. }
  constructor.
  - rewrite Kg. exact Cg.
  - exact R'.
  - exact F'.
  - split.
    + exact (Permutation_NoDup (Permutation_sym (perm_rs rs fs i k Hlen')) Hnd).
    + unfold rs'. rewrite (Permutation_length (perm_rs rs fs i k Hlen')). exact Hcard.
  - intros j Hj. rewrite (SK j (Nf j Hj)) by ks. exact (Cfo j (or_intror Hj)).
  - exists km. split; [ exact (Inth0 0%nat km Hkm) | split; [ rewrite Km; exact Lg | split ] ].
    + rewrite (Kbm _ (or_introl eq_refl)). exact Lb.
    + intros j Hj Ne. apply Inw in Hj as [-> | Hj].
      * exists tk. split; [ exact Lit | split; [ exact Itk | ] ].
        split; [ | split; [ | split ] ]; intros H; exfalso;
          [ exact (Tk1 H) | exact (Tk2 H) | exact (Tk1 H) | exact (Tk2 H) ].
      * exact (kind_u pool m m' j (SK j (Nn j Hj)) (Kd' j Hj Ne)).
  - intros j Hj. apply Inw in Hj as [-> | Hj].
    + exists c, bsc, Ptrofs.zero. exact (conj Clive (conj Hbsc Lcmd)).
    + exact (script_u ge pool m m' j (SK j (Nn j Hj)) (Cs j Hj)).
  - intros j Hj. apply Inw in Hj as [-> | Hj].
    + intros bh t Hin Hb. exfalso. refine (NB bh _ Hb).
      unfold OW.act_pairs in Hin. unfold pins9. cbn [In] in Hin |- *.
      destruct Hin as [E | [E | [E | []]]]; injection E as <- _; inl.
    + exact (act_u ge pool m m' j (SK j (Nn j Hj)) (Ca j Hj)).
  - intros j Hj. apply Inw in Hj as [-> | Hj].
    + split; [ | intros Hb; exfalso; revert Hb ]; apply NB; unfold pins9; cbn [In]; inl.
    + exact (red_u ge pool m m' j (SK j (Nn j Hj)) (Crd j Hj)).
  - destruct Cdb as (Cd1 & Cd2). split; [ rewrite Ks; exact Cd1 | ].
    apply (OW.dflags_ok_ext ge m m'); [ | exact Cd2 ]. intros b Sb.
    exact (K debug._gDebugInfoFlags b PollKeep.dflags_in_ow ltac:(vm_compute; reflexivity) Sb _ _).
  - intros z Hz. assert (Hz' : In z [120; 124; 128; 132; 96; 100; 104; 12]) by exact (mz1 z Hz).
    rewrite (Kbm z (or_intror Hz')). exact (Cst z Hz).
  - destruct Co as (b & Sb & L). exists b. split; [ exact Sb | ].
    intros j Hj. rewrite (K object_list_processor._sObjectListUpdateOrder b ltac:(unfold PollKeep.ow_ids; cbn [In]; inl) ltac:(vm_compute; reflexivity) Sb). exact (L j Hj).
  - intros j Hj. apply Inth in Hj as [(Ei & ->) | Hj].
    + exists c, bsc, Ptrofs.zero. exact (conj (C12 (eq_sym Ei)) (conj Hbsc Lcmd)).
    + exact (script12_u ge pool m m' j (SK j (Nn j (in_nth_concat rs 12 j Hj))) (Cd12 j Hj)).
  - destruct Cct as (b & Sb & L). exists b. split; [ exact Sb | ].
    intros j id Hj. rewrite (K behavior_script._BehaviorCmdTable b ltac:(unfold PollKeep.ow_ids; cbn [In]; inl) ltac:(vm_compute; reflexivity) Sb). exact (L j id Hj).
  - intros j Hj. apply Inw in Hj as [-> | Hj].
    + apply OW.vm_ok_at. exists st0. exact (conj Hst0 Vk).
    + exact (vm_u ge pool m m' j (SK j (Nn j Hj)) (Cvm j Hj)).
  - destruct Csp as (P & no & so & HP & G1 & G2 & G3 & G4 & G5). exists P, no, so. split; [ exact HP | ].
    assert (Kc : forall id, In id PollKeep.ow_ids -> existsb (Pos.eqb id) unl_gids = false ->
               forall ch v, OW.gcell ge id ch v m -> OW.gcell ge id ch v m')
      by (intros id Hin Hn ch v; apply (PollKeep.gcell_K m m'); exact (KG id Hin Hn)).
    split; [ | split; [ | split; [ | split ] ] ];
      (apply Kc; [ unfold PollKeep.ow_ids; cbn [In]; inl | vm_compute; reflexivity | assumption ]).
  - (* the listed surfaces' objects: none is k (no_surf_at) *)
    assert (KS : forall id b, In id OW.surf_gids -> Genv.find_symbol ge id = Some b ->
              forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
    { intros id b Hin Hs. apply (KG id); [ | | exact Hs ];
        unfold OW.surf_gids, FloorList.part_ids in Hin; cbn [In] in Hin;
        destruct Hin as [<- | [<- | [<- | [<- | []]]]];
        first [ solve [ unfold PollKeep.ow_ids; cbn [In]; repeat (first [ left; reflexivity | right ]) ]
              | vm_compute; reflexivity ]. }
    assert (Kc : forall id ch v, In id OW.surf_gids -> OW.gcell ge id ch v m -> OW.gcell ge id ch v m').
    { intros id ch v Hin (b & Hs & L). exists b. rewrite (KS id b Hin Hs). exact (conj Hs L). }
    destruct Cso as (P & no & so & HP & G1 & G2 & LY & W).
    exists P, no, so. split; [ exact HP | split; [ apply Kc; [ left; reflexivity | exact G1 ] | split; [ apply Kc; [ right; left; reflexivity | exact G2 ] | split; [ exact LY | ] ] ] ].
    intros id bp z hd Hin Hs L. pose proof L as L0.
    rewrite (KS id bp ltac:(cbn [OW.surf_gids]; right; right; exact Hin) Hs) in L0.
    destruct (W id bp z hd Hin Hs L0) as (l & Hw & F).
    exists l. rewrite (OW.swalk_ext P no m m' (fun ch z _ _ => KN P HP ch z)). split; [ exact Hw | ].
    apply Forall_forall. intros s Hsl. rewrite Forall_forall in F. destruct (F s Hsl) as (o & -> & N & H).
    exists o. split; [ reflexivity | split; [ exact N | ] ]. rewrite (KN P HP).
    destruct H as [H | (j & Rj & Lo & HA)]; [ left; exact H | right ].
    assert (Nj : j <> k).
    { intros ->. exact (Fsurf P no so id bp z hd l o HP G1 G2 Hin Hs L0 Hw Hsl N Lo). }
    exists j. split; [ exact Rj | split; [ exact Lo | ] ].
    intros a Ha. rewrite (angv_u pool m m' j (SK j Nj) a Ha). exact (HA a Ha).
  - destruct Cco as (C1 & C2).
    assert (Sub : forall id, In id pins9 ->
              (List.length (filter (OW.is_bhv_b ge pool m' id) (concat rs'))
               <= List.length (filter (OW.is_bhv_b ge pool m id) (concat rs)))%nat).
    { intros id Hid. unfold rs'. rewrite (filter_perm_len _ _ _ _ (concat_upd_perm rs i k Hlen')).
      cbn [filter]. rewrite (NBb id Hid). apply OW.filter_len_mono. intros x Hx E.
      rewrite <- (is_bhv_b_u ge pool m m' x (SK x (Nn x Hx))). exact E. }
    assert (P1 : In macro_special_objects._bhvExclamationBox pins9) by (unfold pins9; cbn [In]; inl).
    assert (P2 : In macro_special_objects._bhvCannonClosed pins9) by (unfold pins9; cbn [In]; inl).
    split; [ pose proof (Sub _ P1); lia | pose proof (Sub _ P2); lia ].
  - destruct Cctr as (a & Ga & Ra). exists a. split; [ | exact Ra ].
    apply (PollKeep.gcell_K m m'); [ | exact Ga ].
    apply (KG surface_load._gSurfacesAllocated); [ unfold PollKeep.ow_ids; cbn [In]; inl | vm_compute; reflexivity ].
  - destruct Cter as (T1 & T2 & T3 & T4 & T5 & T6).
    assert (Kme : forall id l, In id PollKeep.ow_ids -> existsb (Pos.eqb id) unl_gids = false ->
               OW.mesh_ok ge id l m -> OW.mesh_ok ge id l m').
    { intros id l Hin Hn (b & Hs & L). exists b. split; [ exact Hs | ].
      intros j x Hj. rewrite (KG id Hin Hn b Hs). exact (L j x Hj). }
    assert (Rb : OW.runs ge pool m' k OW.BOXS = false) by (apply NR; unfold pins1; cbn [In]; inl).
    assert (Rl : OW.runs ge pool m' k OW.LIDS = false) by (apply NR; unfold pins1; cbn [In]; inl).
    split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
    + intros i' j Hj. apply Inth in Hj as [(_ & ->) | Hj].
      * unfold OW.sdyn. rewrite Rb, Rl. intros E. exfalso. exact (E eq_refl).
      * rewrite (sdyn_u ge pool m m' j (SK j (Nn j (in_nth_concat rs i' j Hj)))). exact (T1 i' j Hj).
    + intros i' j Hi' Hj. apply Inth in Hj as [(-> & _) | Hj]; [ exfalso; destruct Hi' as [E | E]; [ exact (N9 E) | exact (N11 E) ] | ].
      rewrite !(runs_u ge pool m m' j (SK j (Nn j (in_nth_concat rs i' j Hj)))). exact (T2 i' j Hi' Hj).
    + unfold rs'. rewrite ObjRing.upd_nth_ne by (intros E; apply N9; symmetry; exact E).
      rewrite (map_ext_in (OW.sdyn ge pool m') (OW.sdyn ge pool m)); [ exact T3 | ].
      intros j Hj. exact (sdyn_u ge pool m m' j (SK j (Nn j (in_nth_concat rs 9 j Hj)))).
    + intros j Hj. apply Inw in Hj as [-> | Hj].
      * exact (OW.coll_set_other ge pool m' k Rb Rl).
      * exact (coll_set_u ge pool m m' j (SK j (Nn j Hj)) (T4 j Hj)).
    + apply Kme; [ unfold PollKeep.ow_ids; cbn [In]; inl | vm_compute; reflexivity | exact T5 ].
    + apply Kme; [ unfold PollKeep.ow_ids; cbn [In]; inl | vm_compute; reflexivity | exact T6 ].
  - exact (OW.scr_ok_ext ge m m' (fun s b H => KSc s b (in_or_app _ _ _ (or_introl H))) Cscr).
  - intros j Hj Lg'. rewrite Km in Lg'.
    destruct (Cmact j Hj Lg') as ((f & Lf & Ef) & (b & Sb & (o & Lc) & Lst)).
    assert (Ejk : j = km).
    { rewrite Lg in Lg'. assert (E : OW.slot_v pool km = OW.slot_v pool j) by exact (some_inj _ _ Lg').
      exact (eq_sym (OW.slot_v_inj pool km j Rkm Hj E)). }
    subst j.
    split; [ exists f; rewrite (SK km Nkm) by ks; exact (conj Lf Ef) | exists b; split; [ exact Sb | split ] ].
    + exists o. rewrite (SK km Nkm) by ks. exact Lc.
    + intros d n Ld Hn. rewrite (SK km Nkm) in Ld by ks.
      pose proof (Lst d n Ld Hn) as Hs. rewrite <- !Z.add_assoc in Hs |- *.
      rewrite !(SK km Nkm) by ks. exact Hs.
  - intros j Hj. apply Inw in Hj as [-> | Hj].
    { exists Int.zero. rewrite Int.unsigned_zero. split; [ exact Lrt | split; intros E; discriminate E ]. }
    pose proof (Nn j Hj) as Nj. destruct (Cresp j Hj) as (t & Lt & R1 & R2). exists t.
    split; [ rewrite (SK j Nj) by ks; exact Lt | split ].
    + intros Et. destruct (R1 Et) as (b & o & Lr & Hor). exists b, o.
      split; [ rewrite (SK j Nj) by ks; exact Lr | ].
      destruct Hor as [Hor | (no & Hg & Hin)]; [ left; exact Hor | right; exists no; split; [ | exact Hin ] ].
      apply (PollKeep.gcell_K m m'); [ | exact Hg ].
      apply (KG surface_load._sSurfaceNodePool); [ unfold PollKeep.ow_ids; cbn [In]; inl | vm_compute; reflexivity ].
    + intros Et. destruct (R2 Et) as (b & o & Lr & Hor). exists b, o.
      rewrite (SK j Nj) by ks. exact (conj Lr Hor).
  - exact G'.
  - intros z v Hz L. assert (Hz' : In z [120; 124; 128; 132; 96; 100; 104; 12]) by exact (mz2 z Hz).
    rewrite (Kbm z (or_intror Hz')) in L.
    destruct (Cmsurf z v Hz L) as [E | (b & o & E & Hs)]; [ left; exact E | right ].
    exists b, o. split; [ exact E | ]. intros P so (s & Ss & Ls). apply (Hs P so). exists s. split; [ exact Ss | ].
    rewrite <- Ls. symmetry.
    apply (KG surface_load._sSurfacePool); [ unfold PollKeep.ow_ids; cbn [In]; inl | vm_compute; reflexivity | exact Ss ].
  - destruct Cpar as (P1 & P2). split.
    + intros j Hj. apply Inw in Hj as [-> | Hj]; [ right; exact Lpar | ].
      rewrite (SK j (Nn j Hj)) by ks. exact (P1 j Hj).
    + intros j id Hj Hid Hr. apply Inw in Hj as [-> | Hj]; [ exact Lpar | ].
      pose proof (Nn j Hj) as Nj.
      rewrite (runs_u ge pool m m' j (SK j Nj)) in Hr. rewrite (SK j Nj) by ks. exact (P2 j id Hj Hid Hr).
  - intros j Hj Lg'. rewrite Km in Lg'.
    assert (Ejk : j = km).
    { rewrite Lg in Lg'. assert (E : OW.slot_v pool km = OW.slot_v pool j) by exact (some_inj _ _ Lg').
      exact (eq_sym (OW.slot_v_inj pool km j Rkm Hj E)). }
    subst j. destruct (Cmvm km Hj Lg') as (st & Hin & Hs & V).
    exists st. exact (conj Hin (conj Hs (vm_at_u ge pool m m' km (SK km Nkm) st Hin V))).
  - apply (OW.anim_ok_ext ge m m'); [ | exact Canim ].
    intros t b Ht Hs. destruct (PollKeep.anim_in_ow t Ht) as (H1 & _).
    apply (KG t H1); [ | exact Hs ].
    assert (A : forallb (fun t => negb (existsb (Pos.eqb t) unl_gids)) OW.anim_ids = true) by (vm_compute; reflexivity).
    exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A t Ht)).
  - destruct Ccls as (T1 & T2). split.
    + intros j t Hj L Ht. apply Inw in Hj as [-> | Hj].
      { exfalso. rewrite Lit in L. injection L as <-. destruct Ht as [E | E]; [ exact (Tk1 E) | exact (Tk2 E) ]. }
      pose proof (Nn j Hj) as Nj. rewrite (SK j Nj) in L by ks.
      exact (sp_vm_u ge pool m m' j (SK j Nj) (T1 j t Hj L Ht)).
    + apply (OW.cls_surf_ext ge pool m m' m').
      * intros id b Hin Hs. apply (KG id); [ | | exact Hs ];
          unfold OW.surf_gids, FloorList.part_ids in Hin; cbn [In] in Hin;
          destruct Hin as [<- | [<- | [<- | [<- | []]]]];
          first [ solve [ unfold PollKeep.ow_ids; cbn [In]; repeat (first [ left; reflexivity | right ]) ]
                | vm_compute; reflexivity ].
      * intros P ? ? HP _ _ ch z _. exact (KN P HP ch z).
      * split; [ exact (proj1 T2) | ]. intros P no so id bp z hd l o j HP Gp Gn Hid Hs L Hw Ho N Hj Lo.
        assert (Nj : j <> k).
        { intros ->. exact (Fsurf P no so id bp z hd l o HP Gp Gn Hid Hs L Hw Ho N Lo). }
        exact (sp_vm_u ge pool m m' j (SK j Nj) (proj2 T2 P no so id bp z hd l o j HP Gp Gn Hid Hs L Hw Ho N Hj Lo)).
  - apply (OW.dp_ok_ext ge m m'); [ | exact Cdp ].
    intros p b Hp Hs.
    assert (A : forallb (fun t => existsb (Pos.eqb t) PollKeep.ow_ids && negb (existsb (Pos.eqb t) unl_gids)) OW.dparams = true)
      by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) A p Hp) as E. apply andb_prop in E as [E1 E2].
    apply existsb_exists in E1 as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
    exact (KG p Hx (proj1 (negb_true_iff _) E2) b Hs).
  - intros j Hj. apply Inw in Hj as [-> | Hj].
    { exists Int.zero. split; [ exact Lnc | rewrite Int.signed_zero; lia ]. }
    destruct (Cnco j Hj) as (n & Ln & Rn). exists n.
    rewrite (SK j (Nn j Hj)) by ks. exact (conj Ln Rn).
  - intros j Hj Lg' a Ha. rewrite Km in Lg'.
    assert (Ejk : j = km).
    { rewrite Lg in Lg'. assert (E : OW.slot_v pool km = OW.slot_v pool j) by exact (some_inj _ _ Lg').
      exact (eq_sym (OW.slot_v_inj pool km j Rkm Hj E)). }
    subst j. destruct (Cmco km Hj Lg' a Ha) as (v & Lv & Sv).
    exists v. unfold OW.O_COLLS in *. rewrite <- !Z.add_assoc in Lv |- *.
    rewrite (SK km Nkm) by ks. exact (conj Lv Sv).
  - (* TIE: the child has no tied oBehavior; Mario's usedObj is listed, so not k *)
    destruct Ctie as (T1 & T3). split.
    + intros j bh Hj Hb Hib. apply Inw in Hj as [-> | Hj].
      * exfalso. refine (NB bh _ Hib). unfold OW.tie_bhvs in Hb. unfold pins9. cbn [In] in Hb |- *.
        destruct Hb as [<- | [<- | [<- | [<- | []]]]]; inl.
      * pose proof (Nn j Hj) as Nj.
        exact (sp_vm_u ge pool m m' j (SK j Nj) (T1 j bh Hj Hb (is_bhv_u' ge pool m m' j (SK j Nj) bh Hib))).
    + intros a La Ha. rewrite (Kbm 12 ltac:(right; cbn [In]; repeat (first [ left; reflexivity | right ]))) in La.
      destruct (T3 a La Ha) as (j & Rj & Lu & Sj & Ij & Pj).
      pose proof (Nn j Ij) as Nj.
      exists j. split; [ exact Rj | split; [ | split; [ | split ] ] ].
      * erewrite Kbm; [ exact Lu | right; cbn [In]; repeat (first [ left; reflexivity | right ]) ].
      * exact (sp_vm_u ge pool m m' j (SK j Nj) Sj).
      * apply Inw. right. exact Ij.
      * exact (OW.pc_run_ext ge pool m m' j (fun id _ => runs_u ge pool m m' j (SK j Nj) id) Pj).
  - (* PINS *)
    intros j Hj. apply Inw in Hj as [-> | Hj]; [ exact (pin_child ge pool m' k c bsc Hbsc Nc Sp) | ].
    pose proof (Nn j Hj) as Nj.
    apply (OW.pin_at_eq' ge pool m m' j (fun id _ => runs_u ge pool m m' j (SK j Nj) id)); [ | | exact (Cpin j Hj) ];
      [ | apply (ld32_SKj pool m m' j (SK j Nj)); ks ].
    intros ch off Hoff Hch.
    assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
    unfold OW.pin_offs, OW.O_BPARAMS in Hoff. cbn [In] in Hoff.
    apply (SK j Nj); try rewrite Hs;
      destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]]]]]]]; ks.
  - (* COIN #2, the count, the ties, the hidden star: the child is neither
       a red coin nor a hidden star; every other slot is kept *)
    assert (Rr : OW.runs ge pool m' k OW.REDS = false) by (apply NR; unfold pins1; cbn [In]; inl).
    assert (Rh : OW.runs ge pool m' k OW.HSTARS = false) by (apply NR; unfold pins1; cbn [In]; inl).
    destruct Cc2 as ((c2 & Hc2 & Cc) & Rc & Tc & (hs & Hhs & Chs) & Th).
    split; [ | split; [ | split; [ | split ] ] ].
    + exists c2. split; [ apply Inw; right; exact Hc2 | ].
      pose proof (Nn c2 Hc2) as N2.
      destruct Cc as (R2 & (b & Hb & B) & (Px & Py & Pz) & F & S).
      split; [ rewrite (runs_u ge pool m m' c2 (SK c2 N2)); exact R2 | ].
      split; [ exists b; rewrite (SK c2 N2) by ks; exact (conj Hb B) | ].
      split; [ unfold OW.can_pos in *; rewrite !(SK c2 N2) by ks; exact (conj Px (conj Py Pz)) | ].
      split; [ rewrite (SK c2 N2) by ks; exact F | ].
      rewrite (SK c2 N2) by (unfold OW.O_INTSTAT; ks). exact S.
    + intros j v Rj Hj Lj.
      assert (Nj : j <> k) by (intros ->; rewrite Rh in Hj; discriminate Hj).
      apply Inw in Rj as [-> | Rj]; [ destruct (Nj eq_refl) | ].
      rewrite (runs_u ge pool m m' j (SK j Nj)) in Hj. rewrite (SK j Nj) in Lj by ks.
      pose proof (Rc j v Rj Hj Lj) as B. unfold OW.rc_cnt in *.
      unfold rs'. rewrite (filter_perm_len _ _ _ _ (concat_upd_perm rs i k Hlen')). cbn [filter].
      unfold OW.rc_pend at 1. rewrite Rr. cbn [andb].
      assert (L : (List.length (filter (OW.rc_pend ge pool m' j) (concat rs))
                   <= List.length (filter (OW.rc_pend ge pool m j) (concat rs)))%nat).
      { apply OW.filter_len_mono. intros x Hx E. pose proof (Nn x Hx) as Nx.
        rewrite (OW.rc_pend_ext ge pool m m' j x) in E; [ exact E | | | | ].
        - exact (runs_u ge pool m m' x (SK x Nx) OW.REDS).
        - rewrite (SK x Nx) by ks. reflexivity.
        - rewrite (SK x Nx) by ks. reflexivity.
        - rewrite (SK x Nx) by (unfold OW.O_INTSTAT; ks). reflexivity. }
      lia.
    + intros j Hj Hr. apply Inw in Hj as [-> | Hj]; [ rewrite Rr in Hr; discriminate Hr | ].
      pose proof (Nn j Hj) as Nj. rewrite (runs_u ge pool m m' j (SK j Nj)) in Hr.
      destruct (Tc j Hj Hr) as (Hb & H6).
      exact (conj (is_bhv_u ge pool m m' j (SK j Nj) _ Hb) (Inth0 _ _ H6)).
    + exists hs. split; [ exact (Inth0 _ _ Hhs) | ].
      pose proof (Nn hs (in_nth_concat rs _ hs Hhs)) as Nh.
      apply (OW.hsl_at_ext ge pool m m' hs); [ exact (runs_u ge pool m m' hs (SK hs Nh) OW.HSTARS) | | | | | | exact Chs ];
        rewrite (SK hs Nh) by ks; reflexivity.
    + intros j Hj Hb. apply Inw in Hj as [-> | Hj].
      { exfalso. revert Hb. apply NB. unfold pins9; cbn [In]; inl. }
      pose proof (Nn j Hj) as Nj. rewrite (runs_u ge pool m m' j (SK j Nj)).
      exact (Th j Hj (is_bhv_u' ge pool m m' j (SK j Nj) _ Hb)).
  - (* BHV: the child's oBehavior is its script (spawned's third fact) *)
    destruct Cbh as (B1 & B3). split.
    + intros j Hj. apply Inw in Hj as [-> | Hj].
      * exists cb. split; [ exact Icb | exists bcb; split; [ exact Hcb | exact Lbh ] ].
      * apply (OW.bhv_at_eq ge pool m m' j); [ apply (SK j (Nn j Hj)); ks | exact (B1 j Hj) ].
    + apply (OW.bh3_ok_ext ge m m'); [ | exact B3 ].
      intros s b Hin Hs. exact (KSc s b (in_or_app _ _ _ (or_intror Hin)) Hs Mint32 0).
  - (* MC2: the child runs no bhvRedCoin; Mario's slot and the others are kept *)
    apply (OW.mc2_keep ge pool gmo m m' (Km _ _)); [ | | | exact Cmc ].
    + intros j a j' Hj Lg' Ha Hn Hj' Le. left. rewrite Lg in Lg'.
      assert (Ejk : j = km) by exact (eq_sym (OW.slot_v_inj pool km j Rkm Hj (some_inj _ _ Lg'))).
      subst j. split; [ exact (OW.coll_in_eq pool m m' km a ltac:(unfold OW.O_NCOLL; apply (SK km Nkm); ks) Hn) | ].
      unfold OW.O_COLLS in *. rewrite <- !Z.add_assoc in Le |- *.
      rewrite (SK km Nkm) in Le by ks. exact Le.
    + intros j s0 _ Es R. destruct (Z.eq_dec j k) as [-> | Nj].
      * exfalso. rewrite (NR s0) in R; [ discriminate R | ].
        destruct Es as [-> | ->]; [ do 5 right; left; reflexivity | do 7 right; left; reflexivity ].
      * rewrite (runs_u ge pool m m' j (SK j Nj)) in R. split; [ exact R | apply (SK j Nj); ks ].
    + (* the child has no such type *)
      intros j _ T F. destruct (Z.eq_dec j k) as [-> | Nj].
      * exfalso. destruct T as (t & Lt & Ht). destruct Sp as (_ & _ & _ & (t' & Lt' & _ & N1 & N2 & _) & _).
        rewrite Lt in Lt'. injection Lt' as <-. destruct Ht as [E | E]; [ exact (N1 E) | exact (N2 E) ].
      * split; [ apply (OW.pty_eq pool m m' j); [ apply (SK j Nj); ks | exact T ] | ].
        unfold OW.off0 in *. rewrite (SK j Nj) in F by ks. exact F.
  - (* FLG (2026-12-25): the child runs none of the scripts, whatever its oFlags *)
    intros j Hj. apply Inw in Hj as [-> | Hj].
    + apply OW.flg_other. intros s Hs. exact (NR s (flg_pinned s Hs)).
    + pose proof (Nn j Hj) as Nj.
      apply (OW.flg_at_ext ge pool m m' j); [ | apply (SK j Nj); unfold OW.O_OFLAGS; ks | intros sv _ _; split; apply (SK j Nj); ks | exact (Cfl j Hj) ].
      intros s _ R. rewrite (runs_u ge pool m m' j (SK j Nj)) in R. exact R.
  - exact (OW.node24_ext pool m m' K24 Cn24).
  - (* PCA (2026-12-27): the child is no pole or cannon; the others' cells *)
    apply (OW.pca_ok_ext ge pool m m' rs rs'); [ | exact Cpca ]. intros j Hj P. apply Inw in Hj as [-> | Hj].
    + exfalso. destruct P as [P | P]; rewrite NR in P by (unfold pins1; cbn [In]; inl); discriminate P.
    + pose proof (Nn j Hj) as Nj. split; [ exact Hj | split ].
      * exact (OW.pc_run_ext ge pool m' m j (fun id _ => eq_sym (runs_u ge pool m m' j (SK j Nj) id)) P).
      * apply (SK j Nj); ks.
  - (* FIX (2026-12-28): the child runs none of the scripts; the others' cells *)
    destruct Cfix as (Cfix & Cstp). split.
    2: { apply (OW.star_par_ext ge pool m m' rs rs'); [ | | | | intros j Hj _; apply Inw; right; exact Hj | exact Cstp ].
         - intros x R. destruct (Z.eq_dec x k) as [-> | Nx];
             [ rewrite (NR OW.HSTARS ltac:(unfold pins1; cbn [In]; inl)) in R; discriminate R | ].
           rewrite (runs_u ge pool m m' x (SK x Nx)) in R. exact R.
         - intros x R. destruct (Z.eq_dec x k) as [-> | Nx];
             [ rewrite (NR OW.MARIOS ltac:(unfold pins1; cbn [In]; inl)) in R; discriminate R | ].
           rewrite (runs_u ge pool m m' x (SK x Nx)) in R. exact R.
         - intros x Hx R. apply Inw in Hx as [-> | Hx]; [ | exact Hx ].
           rewrite (NR OW.HSTARS ltac:(unfold pins1; cbn [In]; inl)) in R. discriminate R.
         - intros x Hx R. apply Inw in Hx as [-> | Hx].
           + rewrite (NR OW.REDS ltac:(unfold pins1; cbn [In]; inl)) in R. discriminate R.
           + pose proof (Nn x Hx) as Nx. rewrite (runs_u ge pool m m' x (SK x Nx)) in R.
             split; [ exact Hx | split; [ exact R | apply (SK x Nx); ks ] ]. }
    intros j Hj. apply Inw in Hj as [-> | Hj].
    + assert (NX : forall id, In id pins1 -> OW.runs ge pool m' k id = true -> False)
        by (intros id Hid R; rewrite (NR id Hid) in R; discriminate R).
      split; [ intros [R | R]; exfalso; revert R; apply NX; unfold pins1; cbn [In]; inl | ].
      split; [ intros s [-> | [-> | ->]] R; exfalso; revert R; apply NX; unfold pins1; cbn [In]; inl | ].
      split; [ | split; [ intros R; exfalso; revert R; apply NX; unfold pins1; cbn [In]; inl
                        | exact (OW.sink_other ge pool m' k (fun s Hs => NR s (sink_pinned s Hs))) ] ].
      intros R j Hj L. destruct (Pos.eq_dec c OW.COINFS) as [Ec | Nx].
      * destruct (Z.eq_dec j k) as [-> | Nj]; [ split; apply NR; unfold pins1; cbn [In]; inl | ].
        rewrite !(runs_u ge pool m m' j (SK j Nj)). exact (Cpc Ec j Hj Nj L).
      * exfalso. rewrite (runs_child ge pool m' k c bsc OW.COINFS Hbsc Lcmd (fun E => Nx (eq_sym E))) in R. discriminate R.
    + pose proof (Nn j Hj) as Nj. apply (OW.fix_at_ext ge pool m m' j); [ | | | | | | | | exact (Cfix j Hj) ].
      * intros id _. exact (runs_u ge pool m m' j (SK j Nj) id).
      * intros x R. destruct (Z.eq_dec x k) as [-> | Nx].
        -- rewrite (NR OW.HSTARS ltac:(unfold pins1; cbn [In]; inl)) in R. discriminate R.
        -- rewrite (runs_u ge pool m m' x (SK x Nx)) in R. exact R.
      * intros x R. destruct (Z.eq_dec x k) as [-> | Nx].
        -- rewrite (NR OW.MARIOS ltac:(unfold pins1; cbn [In]; inl)) in R. discriminate R.
        -- rewrite (runs_u ge pool m m' x (SK x Nx)) in R. exact R.
      * intros _ a Ha. exact (angv_u pool m m' j (SK j Nj) a Ha).
      * apply (SK j Nj); ks.
      * apply (SK j Nj); ks.
      * intros _. exact (KRs j Nj).
      * apply (OW.sink_at_ext ge pool m m' j); [ intros s _; exact (runs_u ge pool m m' j (SK j Nj) s) | ].
        intros s _ _. split; [ | split ]; apply (SK j Nj); ks.
Qed.
