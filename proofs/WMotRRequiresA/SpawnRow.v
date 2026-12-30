(* ====================================================================== *)
(* SpawnRow.v -- a spawn keeps the objects step's ghost; the script       *)
(* command SPAWN_CHILD (28) is PROVED, SPAWN_WATER_DROPLET (55) is dead   *)
(* (GOAL 2 objects, 2026-12-24; dropped from ObjRows.rest_keeps).         *)
(*                                                                        *)
(* took_ghost (THE GENERIC STEP, for any code run by the object in slot  *)
(* kc, the natives' spawn_object calls included): g is the step's ghost   *)
(* (Pobjc) of the real memory m, m' is m after code that took slot k off  *)
(* the free list into ring i and left it a spawned object of script c     *)
(* (SpawnOw.child_cls: child_ok computes it).  Then a ghost g1 of m'      *)
(* exists: m' cut at g's nextblock, with slot kc's script-cursor cells    *)
(* put back to g's.  Asked:                                               *)
(*   - footprint: m' = m off the list links, slot k and the globals ws    *)
(*     (so the child's own position / angle / scale / velocity / hitbox / *)
(*     params stores are free);                                           *)
(*   - values: SpawnNv.NI for every load-closed S (its recognizer nv_body *)
(*     gives it for a function whose calls are the spawn tree's);         *)
(*   - SpawnOw.no_surf_at at m, SpawnOw.spawned and angular velocity 0 at   *)
(*     m'.                                                                *)
(* took_ghost: the same with the pool FULL: slot k is ring 12's     *)
(* head, unloaded first (mm is the memory between), then handed out.      *)
(* Nothing is asked of k: obj_w at g says what no_surf_at says (FullPool's  *)
(* victim lemmas); only the running object must not be k (run_not12: a    *)
(* script that spawns is never in ring 12).                               *)
(* sc_k: SPAWN_CHILD's row, at INV_k (row_k: any command that spawns).    *)
(* wd_k / wd_free_k: no live script runs SPAWN_WATER_DROPLET: its child   *)
(* bhvWaterDroplet is a water mover, which obj_w bars from ring 12, and   *)
(* its two scripts are cut from the live ones (ObjWorld.water_cut).       *)
(* ====================================================================== *)

From Coq Require Import ZArith Lia List Bool Permutation.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario
  area behavior_script behavior_data platform_displacement graph_node object_helpers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs Require Import WMotRWorld.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjCreate ObjMake ObjOrigin ObjCopy ObjGeo ObjSelf
  ObjCensus FloorList PollKeep ClearKeep BhvStep CannonKeep ObjFamily ObjInv ObjExit ObjRows SpawnOw SpawnNv SpawnPc FullPool UnloadSharp
  UnloadObj UnloadPc UnloadOw CapAudio AudioInv LsContract FfWorld StepFree.
From SM64.Proofs Require Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := behavior_script.
Module CM := SM64.Proofs.Interp.CMem.

(* ---------------------------------------------------------------------- *)
(* 1. The overlay: m cut at g's nextblock, with g's bytes in one window.   *)
(* ---------------------------------------------------------------------- *)
Lemma setN_get : forall n lo c d z,
  ZMap.get z (Mem.setN (Mem.getN n lo c) lo d)
  = if zle lo z && zlt z (lo + Z.of_nat n) then ZMap.get z c else ZMap.get z d.
Proof.
  induction n as [| n IH]; intros lo c d z.
  - cbn [Mem.getN Mem.setN]. destruct (zle lo z), (zlt z (lo + Z.of_nat 0)); cbn [andb proj_sumbool]; try reflexivity; lia.
  - change (Mem.getN (S n) lo c) with (ZMap.get lo c :: Mem.getN n (lo + 1) c).
    cbn [Mem.setN]. rewrite IH. rewrite Nat2Z.inj_succ. destruct (Z.eq_dec z lo) as [-> | Ne].
    + destruct (zle (lo + 1) lo); [ lia | ]. cbn [andb proj_sumbool]. rewrite ZMap.gss.
      destruct (zle lo lo); [ | lia ]. destruct (zlt lo (lo + Z.succ (Z.of_nat n))); [ reflexivity | lia ].
    + rewrite ZMap.gso by exact Ne.
      destruct (zle (lo + 1) z), (zlt z (lo + 1 + Z.of_nat n)), (zle lo z), (zlt z (lo + Z.succ (Z.of_nat n)));
        cbn [andb proj_sumbool]; try reflexivity; lia.
Qed.

Definition ovc (g m : mem) (b0 : block) (lo : Z) (n : nat) : PMap.t (ZMap.t memval) :=
  PMap.set b0 (Mem.setN (Mem.getN n lo (Mem.mem_contents g) !! b0) lo (Mem.mem_contents m) !! b0) (Mem.mem_contents m).

Definition ov (g m : mem) (b0 : block) (lo : Z) (n : nat) : mem.
Proof.
  refine (Mem.mkmem (ovc g m b0 lo n) (ObjExit.acc_cut (Mem.nextblock g) m) (Mem.nextblock g) _ _ _).
  - intros b ofs. rewrite ObjExit.acc_cut_get. destruct (plt b (Mem.nextblock g)); [ apply Mem.access_max | exact I ].
  - intros b ofs k H. rewrite ObjExit.acc_cut_get.
    destruct (plt b (Mem.nextblock g)) as [P | _]; [ contradiction | reflexivity ].
  - intros b. unfold ovc. rewrite PMap.gsspec. destruct (peq b b0) as [_ | _]; [ | apply Mem.contents_default ].
    rewrite Mem.setN_default. apply Mem.contents_default.
Defined.

Definition win (b0 : block) (lo : Z) (n : nat) (b : block) (z : Z) : Prop := b = b0 /\ lo <= z < lo + Z.of_nat n.

Lemma ov_in : forall g m b0 lo n b z, win b0 lo n b z ->
  ZMap.get z (Mem.mem_contents (ov g m b0 lo n)) !! b = ZMap.get z (Mem.mem_contents g) !! b.
Proof.
  intros g m b0 lo n b z (-> & Hz). unfold ov. cbn [Mem.mem_contents]. unfold ovc. rewrite PMap.gss, setN_get.
  destruct (zle lo z); [ | lia ]. destruct (zlt z (lo + Z.of_nat n)); [ reflexivity | lia ].
Qed.
Lemma ov_out : forall g m b0 lo n b z, ~ win b0 lo n b z ->
  ZMap.get z (Mem.mem_contents (ov g m b0 lo n)) !! b = ZMap.get z (Mem.mem_contents m) !! b.
Proof.
  intros g m b0 lo n b z N. unfold ov. cbn [Mem.mem_contents]. unfold ovc. rewrite PMap.gsspec.
  destruct (peq b b0) as [-> | _]; [ | reflexivity ]. rewrite setN_get.
  destruct (zle lo z); [ | reflexivity ]. destruct (zlt z (lo + Z.of_nat n)); [ | reflexivity ].
  exfalso. apply N. split; [ reflexivity | lia ].
Qed.
Lemma ov_perm : forall g m b0 lo n b o k p, Plt b (Mem.nextblock g) ->
  (Mem.perm (ov g m b0 lo n) b o k p <-> Mem.perm m b o k p).
Proof.
  intros g m b0 lo n b o k p V. unfold Mem.perm, ov. cbn [Mem.mem_access]. rewrite ObjExit.acc_cut_get.
  destruct (plt b (Mem.nextblock g)); [ apply iff_refl | contradiction ].
Qed.
Lemma win_dec : forall b0 lo n b z, win b0 lo n b z \/ ~ win b0 lo n b z.
Proof.
  intros b0 lo n b z. unfold win. destruct (peq b b0); [ | right; tauto ].
  destruct (zle lo z); [ | right; lia ]. destruct (zlt z (lo + Z.of_nat n)); [ left; auto | right; lia ].
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. Bricks                                                               *)
(* ---------------------------------------------------------------------- *)
Lemma free_eq' : forall m m' pool fl,
  (forall z, OW.ld32 m' pool (z * OW.OSZ + OW.O_NEXT) = OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)) ->
  (forall z, OW.ld32 m' fl z = OW.ld32 m fl z) -> OW.free_list m' pool fl = OW.free_list m pool fl.
Proof.
  intros m m' pool fl Kp Kf. unfold OW.free_list. rewrite Kf.
  destruct (OW.ld32 m fl OW.O_NEXT) as [nx |]; [ | reflexivity ].
  generalize OW.WFUEL. intros n. revert nx. induction n as [| n IH]; intros cur; cbn [OW.free_from]; [ reflexivity | ].
  destruct (OW.veqb cur Vnullptr); [ reflexivity | ].
  destruct cur as [ | | | | | b o ]; try reflexivity.
  destruct (eq_block b pool); [ | reflexivity ].
  destruct (OW.slot_of (Ptrofs.unsigned o)) eqn:E; [ | reflexivity ].
  destruct (PollKeep.slot_of_eq _ _ E) as (Eo & _). rewrite Eo, (Kp z).
  destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
  rewrite IH. reflexivity.
Qed.

(* a walk survives in a memory with the block's loads *)
Lemma swalk_mono : forall (g m : mem) P no,
  (forall ch z v, Mem.load ch g P z = Some v -> Mem.load ch m P z = Some v) ->
  forall f v l, OW.swalk P no g f v = Some l -> OW.swalk P no m f v = Some l.
Proof.
  intros g m P no K f. induction f as [| f IH]; intros v l H; [ discriminate H | ].
  cbn [OW.swalk] in H |- *. destruct v as [ | i | | | | b o ]; try exact H.
  destruct (Pos.eqb b P) eqn:Eb; [ | discriminate H ]. apply Pos.eqb_eq in Eb. subst b.
  destruct (OW.in_np no (Ptrofs.unsigned o)); [ cbn [andb] in H |- * | discriminate H ].
  rewrite !CM.load_eq in H. rewrite !CM.load_eq.
  destruct (Mem.load Mint32 g P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_SURF)))) eqn:L1; [ | discriminate H ].
  destruct (Mem.load Mint32 g P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_NEXT)))) as [nx |] eqn:L2; [ | discriminate H ].
  rewrite (K _ _ _ L1), (K _ _ _ L2).
  destruct (OW.swalk P no g f nx) as [l' |] eqn:Hw; [ | discriminate H ].
  rewrite (IH nx l' Hw). exact H.
Qed.

(* the ids the transfers read are not the pool's nor the cursor's *)
Definition off2 (id : ident) : bool := negb (Pos.eqb id OLP._gObjectPool) && negb (Pos.eqb id BS._gCurBhvCommand).
Lemma part_off2 : forallb off2 FloorList.part_ids = true.
Proof. vm_compute. reflexivity. Qed.

(* the spawn tree's globals are SafeB, from the capstone's SafeB_syms_ok *)
Theorem gs_safe : forall lp SafeB, SafeB_syms_ok lp SafeB ->
  forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol (lp_ge lp) x = Some b -> SafeB b.
Proof. intros lp SafeB H x b Hx Hs. exact (sbs_ptr _ _ H x b (SpawnBodies.sb_gs_sub x Hx) Hs). Qed.

(* ws: also apart from what the step's own cells and the budget gate are *)
Definition ws_ok2 (ws : list ident) : bool :=
  forallb (fun x => SpawnPc.notin [surface_load._gTimeStopState; BS._gCurrentObject; platform_displacement._gMarioPlatform] x) ws.

(* ---- which script may be a child, computed ---- *)
(* over variable tables: with the real ones in the term the Qed conversion
   unfolds them and does not end *)
Definition child_okt (live scrs pins l12 : list ident) (tab : list vst) (c : ident) (i : nat) : bool :=
  existsb (Pos.eqb c) live && existsb (Pos.eqb c) scrs && existsb (vst_eqb {| v_s := c; v_i := 0; v_k := [] |}) tab
  && negb (existsb (Pos.eqb c) pins) && negb (Nat.eqb i 9) && negb (Nat.eqb i 11)
  && (negb (Nat.eqb i 12) || existsb (Pos.eqb c) l12).
Definition child_ok : ident -> nat -> bool :=
  child_okt OW.live_bhvs OW.bhv_ids SpawnOw.pinned_scripts ObjCensus.live12 vm_tab.

Lemma ex_in : forall c l, existsb (Pos.eqb c) l = true -> In c l.
Proof. intros c l H. apply existsb_exists in H as (x & Hx & E). apply Pos.eqb_eq in E. subst x. exact Hx. Qed.

Lemma child_okt_cls : forall live scrs pins l12 tab c i, child_okt live scrs pins l12 tab c i = true ->
  In c live /\ In c scrs /\ (exists st, In st tab /\ v_s st = c /\ v_i st = 0%nat /\ v_k st = [])
  /\ ~ In c pins /\ i <> 9%nat /\ i <> 11%nat /\ (i = 12%nat -> In c l12).
Proof.
  intros live scrs pins l12 tab c i H. unfold child_okt in H.
  apply andb_prop in H as [H A6]. apply andb_prop in H as [H A5]. apply andb_prop in H as [H A4].
  apply andb_prop in H as [H A3]. apply andb_prop in H as [H A2]. apply andb_prop in H as [A1 A7].
  apply negb_true_iff in A3, A4, A5. apply Nat.eqb_neq in A4, A5.
  split; [ exact (ex_in _ _ A1) | split; [ exact (ex_in _ _ A7) | split; [ | split; [ | split; [ exact A4 | split; [ exact A5 | ] ] ] ] ] ].
  - apply existsb_exists in A2 as (st & Hst & E). apply BhvStep.vst_eqb_eq in E. subst st.
    exact (ex_intro _ _ (conj Hst (conj eq_refl (conj eq_refl eq_refl)))).
  - intros Hin. assert (T : existsb (Pos.eqb c) pins = true)
      by (apply existsb_exists; exists c; split; [ exact Hin | apply Pos.eqb_refl ]).
    rewrite T in A3. discriminate A3.
  - intros ->. rewrite Nat.eqb_refl in A6. exact (ex_in _ _ A6).
Qed.
Lemma child_ok_cls : forall c i, child_ok c i = true -> SpawnOw.child_cls c i.
Proof. exact (child_okt_cls OW.live_bhvs OW.bhv_ids SpawnOw.pinned_scripts ObjCensus.live12 vm_tab). Qed.

(* the same with the coin formation's child let in *)
Definition child_okf : ident -> nat -> bool :=
  child_okt OW.live_bhvs OW.bhv_ids SpawnOw.pins1 ObjCensus.live12 vm_tab.
Lemma child_okf_cls : forall c i, child_okf c i = true ->
  In c OW.live_bhvs /\ In c OW.bhv_ids /\ (exists st, In st vm_tab /\ v_s st = c /\ v_i st = 0%nat /\ v_k st = [])
  /\ ~ In c SpawnOw.pins1 /\ i <> 9%nat /\ i <> 11%nat /\ (i = 12%nat -> In c ObjCensus.live12).
Proof. exact (child_okt_cls OW.live_bhvs OW.bhv_ids SpawnOw.pins1 ObjCensus.live12 vm_tab). Qed.
Lemma child_okf_at : forall ge pool m m' k c i, child_okf c i = true ->
  (c = OW.COINFS -> forall j, 0 <= j < OW.NSLOT -> j <> k ->
     Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_PARENT) = Some (OW.slot_v pool j) ->
     OW.runs ge pool m j OW.HSTARS = false /\ OW.runs ge pool m j OW.MARIOS = false) ->
  SpawnOw.child_at ge pool m m' k c i.
Proof.
  intros ge pool m m' k c i H P.
  exact (conj (child_okf_cls c i H) P).
Qed.
Lemma child_ok_okf : forall c i, child_ok c i = true -> child_okf c i = true.
Proof.
  intros c i. unfold child_ok, child_okf.
  generalize OW.live_bhvs OW.bhv_ids ObjCensus.live12 vm_tab. intros l1 l2 l3 l4. unfold child_okt, SpawnOw.pinned_scripts.
  cbn [existsb]. rewrite negb_orb. intros H. repeat (apply andb_prop in H as [H ?]).
  match goal with K : negb _ && negb _ = true |- _ => apply andb_prop in K as [_ K] end.
  repeat match goal with K : _ = true |- _ => rewrite K; clear K end. reflexivity.
Qed.

(* ---------------------------------------------------------------------- *)
(* 3. The ghost step                                                       *)
(* ---------------------------------------------------------------------- *)
(* the rings the slot is appended to: unchanged, or ring 12 without its head *)
Definition popped (rs rs0 : list (list Z)) (k : Z) : Prop :=
  rs0 = rs \/ exists l, nth 12%nat rs [] = k :: l /\ rs0 = ObjRing.upd rs 12 l.
Lemma pop_len : forall rs rs0 k, popped rs rs0 k -> List.length rs0 = List.length rs.
Proof. intros rs rs0 k [-> | (l & _ & ->)]; [ reflexivity | apply ObjRing.upd_length ]. Qed.
Lemma pop_ne : forall rs rs0 k L, popped rs rs0 k -> L <> 12%nat -> nth L rs0 [] = nth L rs [].
Proof. intros rs rs0 k L [-> | (l & _ & ->)] N; [ reflexivity | apply ObjRing.upd_nth_ne; exact N ]. Qed.
Lemma pop_in : forall rs rs0 k L j, popped rs rs0 k -> List.length rs = OW.NLIST -> j <> k ->
  In j (nth L rs []) -> In j (nth L rs0 []).
Proof.
  intros rs rs0 k L j H Hlen Nj Hj. destruct (Nat.eq_dec L 12) as [-> | N];
    [ | rewrite (pop_ne rs rs0 k L H N); exact Hj ].
  destruct H as [-> | (l & E & ->)]; [ exact Hj | ].
  rewrite ObjRing.upd_nth_eq by (rewrite Hlen; unfold OW.NLIST; lia). rewrite E in Hj.
  destruct Hj as [<- | Hj]; [ contradiction | exact Hj ].
Qed.

Section SR.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Notation scr := (BhvStep.scr_b lp).

  Variables (pool bcc la fl bpg : block) (kc : Z).
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation oc := (kc * OW.OSZ).
  Notation Pfr := (BhvStep.Pfr pool oc bcc).

  Lemma SNE : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    Pos.eqb id1 id2 = false -> b1 <> b2.
  Proof.
    intros id1 id2 b1 b2 H1 H2 Ne ->. assert (E : id1 = id2) by (eapply Genv.genv_vars_inj; eassumption).
    subst id2. rewrite Pos.eqb_refl in Ne. discriminate Ne.
  Qed.

  Ltac ksz := unfold BhvStep.Pfr, OW.O_CMD, OW.O_STK, OW.OSZ, OW.NSLOT in *; cbn [size_chunk] in *; lia.

  (* ---- transfers along Pfr: nothing the object world's lists, the fresh
     clause or the child's facts read is a cursor cell ---- *)
  Section TR.
    Variables a b : mem.
    Hypothesis U : Mem.unchanged_on Pfr a b.
    Hypothesis Va : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block a x.

    Lemma tl : forall ch x z, Mem.valid_block a x -> x <> bcc ->
      (x <> pool \/ forall i, z <= i < z + size_chunk ch -> ~ (oc + 460 <= i < oc + 502)) ->
      Mem.load ch b x z = Mem.load ch a x z.
    Proof.
      intros ch x z V N H. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i Hi.
      split; [ exact N | ]. intros (E & R). destruct H as [H | H]; [ exact (H E) | ].
      apply (H i Hi). unfold OW.O_CMD, OW.O_STK in R. lia.
    Qed.
    Lemma tsym : forall id x, Genv.find_symbol G id = Some x -> off2 id = true ->
      forall ch z, Mem.load ch b x z = Mem.load ch a x z.
    Proof.
      intros id x Hs N ch z. unfold off2 in N. apply andb_prop in N as [N1 N2]. apply negb_true_iff in N1, N2.
      apply tl; [ exact (Va id x Hs) | exact (SNE _ _ _ _ Hs Hbcc N2) | left; exact (SNE _ _ _ _ Hs Hp N1) ].
    Qed.
    Lemma tslot : forall ch j off, 0 <= off -> off + size_chunk ch <= 608 ->
      (j <> kc \/ off + size_chunk ch <= 460 \/ 502 <= off) ->
      Mem.load ch b pool (j * OW.OSZ + off) = Mem.load ch a pool (j * OW.OSZ + off).
    Proof.
      intros ch j off H1 H2 H3. apply tl; [ exact (Va _ _ Hp) | exact (SNE _ _ _ _ Hp Hbcc eq_refl) | right ].
      intros i Hi R. unfold OW.OSZ in *. lia.
    Qed.

    Lemma t_rings : OW.rings b pool la = OW.rings a pool la.
    Proof.
      apply CannonKeep.rings_eq'.
      - intros z off Ho. unfold OW.ld32. rewrite !CM.load_eq.
        apply tslot; destruct Ho as [-> | ->]; unfold OW.O_PREV, OW.O_NEXT; cbn [size_chunk]; lia.
      - intros z. unfold OW.ld32. rewrite !CM.load_eq. exact (tsym _ _ Hl eq_refl Mint32 z).
    Qed.
    Lemma t_free : OW.free_list b pool fl = OW.free_list a pool fl.
    Proof.
      apply free_eq'.
      - intros z. unfold OW.ld32. rewrite !CM.load_eq. apply tslot; unfold OW.O_NEXT; cbn [size_chunk]; lia.
      - intros z. unfold OW.ld32. rewrite !CM.load_eq. exact (tsym _ _ Hf eq_refl Mint32 z).
    Qed.
    Lemma t_gfx : OW.gfx_ok G pool b -> OW.gfx_ok G pool a.
    Proof.
      intros H x Hx. destruct (H x Hx) as (H1 & H2). split.
      - intros j Hj. pose proof (H1 j Hj) as H0.
        rewrite !tslot in H0 by (unfold OW.G_PAR, OW.G_PREV, OW.G_NEXT; cbn [size_chunk]; lia). exact H0.
      - rewrite !(tsym _ _ Hx eq_refl) in H2. exact H2.
    Qed.
    Lemma t_spawned : forall k bsc, k <> kc -> SpawnOw.spawned_w G pool b k bsc -> SpawnOw.spawned_w G pool a k bsc.
    Proof.
      intros k bsc Ne H. unfold SpawnOw.spawned_w, SpawnOw.bhv_child in *. destruct H as (H1 & H2 & (id & bh & I1 & I2 & I3 & H3) & H).
      cut (Mem.load Mint32 a pool (k * OW.OSZ + OW.O_BHV) = Some (Vptr bh Ptrofs.zero)); [ intros H3' | clear H ].
      2: { rewrite tslot in H3 by (first [ left; exact Ne | unfold OW.O_BHV; cbn [size_chunk]; lia ]). exact H3. }
      split; [ | split; [ | split; [ exists id, bh; exact (conj I1 (conj I2 (conj I3 H3'))) | ] ] ]; clear H3 H3'; revert H1 H2 H; intros H1 H2 H;
        [ clear H H2; rename H1 into H | clear H H1; rename H2 into H | ].
      all:      rewrite !tslot in H by (first [ left; exact Ne | unfold OW.O_CMD, OW.O_SIDX, OW.O_BHV, O_INTERACT_TYPE, RAW_OFF, OW.O_RTYPE, OW.O_NCOLL,
        OW.O_PARENT; cbn [size_chunk]; lia ]). exact H.
    Qed.

    Lemma t_fresh : forall k, SpawnOw.no_surf_at G pool b k -> SpawnOw.no_surf_at G pool a k.
    Proof.
      intros k F1 P no so id bp z hd l o HP (x1 & X1 & L1) (x2 & X2 & L2) Hin Hs L W Hl' Ho L'.
        assert (NG : forall id' x, Genv.find_symbol G id' = Some x -> P <> x).
        { intros id' x Hs' ->. pose proof (Genv.genv_symb_range _ _ Hs') as R. unfold Plt, Ple in *. lia. }
        assert (MP : forall ch z' v, Mem.load ch a P z' = Some v -> Mem.load ch b P z' = Some v).
        { intros ch z' v Lv. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact Lv ].
          intros i _. split; [ exact (NG _ _ Hbcc) | intros (E & _); exact (NG _ _ Hp E) ]. }
        apply (F1 P no so id bp z hd l o HP); [ | | exact Hin | exact Hs | | | exact Hl' | exact Ho | exact (MP _ _ _ L') ].
        + exists x1. split; [ exact X1 | rewrite (tsym _ _ X1 eq_refl); exact L1 ].
        + exists x2. split; [ exact X2 | rewrite (tsym _ _ X2 eq_refl); exact L2 ].
        + rewrite (tsym _ _ Hs (proj1 (forallb_forall _ _) part_off2 id Hin)). exact L.
        + exact (swalk_mono a b P no MP _ _ _ W).
    Qed.
  End TR.

  Variable ws : list ident.
  Hypothesis Hws : SpawnPc.ws_ok1 ws = true.
  Hypothesis Hws2 : ws_ok2 ws = true.
  Hypothesis Hcw : In BS._gCurBhvCommand ws.

  (* the step's ghost g of the real memory m *)
  Variables (g m m' : mem).
  Hypothesis HP : Pobjc g.
  Hypothesis Hle : Ple (Mem.nextblock g) (Mem.nextblock m).
  Hypothesis Ug : Mem.unchanged_on Pfr g m.
  Hypothesis Ng : BhvStep.nvB scr g m.
  (* the script cursor points into a script *)
  Hypothesis Hcur : exists b o, scr b /\ Mem.load Mint32 m bcc 0 = Some (Vptr b o).
  (* the values the code may leave *)
  Hypothesis HN : forall S : block -> Prop,
    (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
    (forall b, scr b -> S b) ->
    SpawnNv.RC lp S m -> SpawnNv.NI S m m'.

  (* rs: the entry's rings; rs0: those slot k is appended to *)
  Variables (rs rs0 : list (list Z)) (k : Z) (i : nat) (c : ident) (bsc : block).
  (* the footprint *)
  Definition KW (b : block) (z : Z) : Prop :=
    ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z /\ ~ rgb lp ws b.
  Hypothesis U : Mem.unchanged_on KW m m'.

  Hypothesis Hr : OW.rings m pool la = Some rs.
  Hypothesis k_kc : k <> kc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Hypothesis Hi : (i < OW.NLIST)%nat.
  Hypothesis Hc : SpawnOw.child_at G pool g m' k c i.
  Hypothesis Hbsc : Genv.find_symbol G c = Some bsc.
  Hypothesis Hr1 : OW.rings m' pool la = Some (ObjRing.upd rs0 i (nth i rs0 [] ++ [k])).
  Hypothesis Hg1 : OW.gfx_ok G pool m'.
  Hypothesis Hsp : SpawnOw.spawned_w G pool m' k bsc.
  Hypothesis Hav : forall a, In a OW.ANGV -> Mem.load Mint32 m' pool (k * OW.OSZ + (136 + 4 * a)) = Some (Vint Int.zero).

  Notation g1 := (ov g m' pool (oc + 460) 42).

  Lemma vsym : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x.
  Proof. intros id x Hs. exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hs). Qed.

  Lemma rings_g : OW.rings g pool la = Some rs.
  Proof. rewrite <- (t_rings g m Ug vsym). exact Hr. Qed.
  Lemma pool_ws : ~ rgb lp ws pool.
  Proof.
    intros (id & Hid & Hs). assert (E : id = OLP._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption). subst id.
    pose proof (proj1 (forallb_forall _ _) Hws _ Hid) as A. cbv beta in A.
    apply andb_prop in A as [A _]. apply andb_prop in A as [A _]. apply andb_prop in A as [_ A].
    vm_compute in A. discriminate A.
  Qed.

  (* a cell of a slot other than k, off its links *)
  Lemma kw_slot : forall j z, 0 <= j < OW.NSLOT -> j <> k -> j * OW.OSZ + 104 <= z < j * OW.OSZ + 608 -> KW pool z.
  Proof.
    intros j z Hj Ne Hz. pose proof (SNE _ _ _ _ Hp Hl eq_refl) as Npl. pose proof (SNE _ _ _ _ Hp Hf eq_refl) as Npf.
    pose proof (SNE _ _ _ _ Hp Hb eq_refl) as Npb. unfold OW.OSZ in *.
    split; [ split | split; [ | exact pool_ws ] ].
    - intros [(_ & j' & Hj' & Hz') | (E & _)]; [ | exact (Npb E) ].
      unfold OW.G_PREV, OW.G_CHILD, OW.OSZ in Hz'. lia.
    - intros [(_ & j' & Hj' & Hz') | [E | E]]; [ | exact (Npl E) | exact (Npf E) ].
      unfold OW.O_NEXT, OW.O_PREV, OW.OSZ in Hz'. lia.
    - unfold ObjCreate.KP. right. try unfold OW.OSZ.
      destruct (Z.lt_ge_cases k j) as [Hx | Hx]; [ right; left; lia | left; lia ].
  Qed.
  Lemma kw_win : forall b z, win pool (oc + 460) 42 b z -> KW b z.
  Proof. intros b z (-> & Hz). apply (kw_slot kc z Hkc (not_eq_sym k_kc)). lia. Qed.
  (* a kept cell off the window is the step's Pfr *)
  Lemma kw_pfr : forall b z, KW b z -> ~ win pool (oc + 460) 42 b z -> Pfr b z.
  Proof.
    intros b z (_ & _ & N) W. split.
    - intros ->. apply N. exists BS._gCurBhvCommand. exact (conj Hcw Hbcc).
    - intros (E & R). apply W. split; [ exact E | ]. unfold OW.O_CMD, OW.O_STK in R. lia.
  Qed.
  Lemma pfr_win : forall b z, Pfr b z -> ~ win pool (oc + 460) 42 b z.
  Proof. intros b z (_ & N) (E & R). apply N. split; [ exact E | ]. unfold OW.O_CMD, OW.O_STK. lia. Qed.

  (* the sets the value walk runs at *)
  Lemma rc_of : forall S : block -> Prop, (forall b, scr b -> S b) -> (forall b, S b -> Plt b (Mem.nextblock g)) ->
    (forall b ofs b' o', S b -> Mem.loadv Mptr g (Vptr b ofs) = Some (Vptr b' o') -> S b') -> SpawnNv.RC lp S m.
  Proof.
    intros S Hs Hv R7. split; [ split | ].
    - intros b Hb'. exact (Plt_Ple_trans _ _ _ (Hv b Hb') Hle).
    - exact (BhvStep.closed_nvB S scr g m Ng Hs Hv R7).
    - intros b Hs'. unfold SpawnNv.CUR in Hs'. change BhvStep.BS._gCurBhvCommand with BS._gCurBhvCommand in Hs'.
      rewrite Hbcc in Hs'. injection Hs' as <-.
      split; [ exact (Plt_Ple_trans _ _ _ (vsym _ _ Hbcc) Hle) | ].
      intros v L. destruct Hcur as (b' & o' & Hb' & L'). rewrite L' in L. injection L as <-. intros bx ox E. injection E as <- _. exact (Hs b' Hb').
  Qed.

  Lemma ni_safe : SpawnNv.NI SafeB m m'.
  Proof.
    pose proof HP as ((_ & _ & HM) & _).
    apply (HN SafeB HSafeB_gs HSafeB_scr). apply (rc_of SafeB HSafeB_scr).
    - intros b Hb'. exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g HM b Hb').
    - intros b ofs b' o' Hb' L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' HM Hb' L).
  Qed.
  Lemma le_mm : Ple (Mem.nextblock m) (Mem.nextblock m').
  Proof. exact (proj1 (proj1 ni_safe)). Qed.

  Lemma pm : forall b o p q, Plt b (Mem.nextblock g) -> (Mem.perm m' b o p q <-> Mem.perm g b o p q).
  Proof.
    intros b o p q V. rewrite <- (proj1 Ng b o p q V).
    exact (proj2 ni_safe b o p q (Plt_Ple_trans _ _ _ V Hle)).
  Qed.
  Lemma pg1 : BhvStep.pback g g1.
  Proof. intros b o p q V. rewrite (ov_perm g m' _ _ _ b o p q V). exact (pm b o p q V). Qed.

  (* what g1 changed is what the code changed, or the step before it *)
  Lemma nv_g1 : forall S : block -> Prop, (forall b, scr b -> S b) -> SpawnNv.NI S m m' -> BhvStep.nvB S g g1.
  Proof.
    intros S Hs N. split; [ exact pg1 | ]. intros b z V Pr Ne.
    destruct (win_dec pool (oc + 460) 42 b z) as [W | W]; [ rewrite (ov_in _ _ _ _ _ _ _ W) in Ne; exfalso; exact (Ne eq_refl) | ].
    rewrite (ov_out _ _ _ _ _ _ _ W) in *.
    apply (proj1 (ov_perm g m' _ _ _ b z Cur Readable V)) in Pr.
    pose proof (Plt_Ple_trans _ _ _ V Hle) as Vm.
    destruct (BhvStep.memval_eq_dec (ZMap.get z (Mem.mem_contents m') !! b) (ZMap.get z (Mem.mem_contents m) !! b)) as [E | E].
    - assert (Pm : Mem.perm m b z Cur Readable) by exact (proj1 (proj2 N b z Cur Readable Vm) Pr).
      rewrite E in Ne |- *. pose proof (proj2 Ng b z V Pm Ne) as Ok.
      destruct (ZMap.get z (Mem.mem_contents m) !! b) as [ | | [ | | | | | bp o ] q n ]; try exact I. exact (Hs bp Ok).
    - exact (proj2 (proj1 N) b z Vm Pr E).
  Qed.

  Lemma u_gg1 : Mem.unchanged_on KW g g1.
  Proof.
    constructor.
    - apply Ple_refl.
    - intros b z p q _ V. symmetry. exact (pg1 b z p q V).
    - intros b z HK Pr. pose proof (Mem.perm_valid_block _ _ _ _ _ Pr) as V.
      destruct (win_dec pool (oc + 460) 42 b z) as [W | W]; [ exact (ov_in _ _ _ _ _ _ _ W) | ].
      rewrite (ov_out _ _ _ _ _ _ _ W).
      assert (Pm : Mem.perm m b z Cur Readable) by exact (proj2 (proj1 Ng b z Cur Readable V) Pr).
      rewrite (Mem.unchanged_on_contents _ _ _ U b z HK Pm).
      exact (Mem.unchanged_on_contents _ _ _ Ug b z (kw_pfr b z HK W) Pr).
  Qed.

  Lemma win_gg1 : Mem.unchanged_on (win pool (oc + 460) 42) g g1.
  Proof. exact (Mem.unchanged_on_implies _ _ _ _ u_gg1 (fun b z H _ => kw_win b z H)). Qed.

  Lemma u_g1m : Mem.unchanged_on Pfr g1 m'.
  Proof.
    constructor.
    - exact (Ple_trans _ _ _ Hle le_mm).
    - intros b z p q _ V. exact (ov_perm g m' _ _ _ b z p q V).
    - intros b z HF _. symmetry. exact (ov_out _ _ _ _ _ _ _ (pfr_win b z HF)).
  Qed.
  Lemma nv_g1m : BhvStep.nvB scr g1 m'.
  Proof.
    split; [ intros b z p q V; symmetry; exact (ov_perm g m' _ _ _ b z p q V) | ].
    intros b z V Pr Ne.
    destruct (win_dec pool (oc + 460) 42 b z) as [W | W]; [ | rewrite (ov_out _ _ _ _ _ _ _ W) in Ne; exfalso; exact (Ne eq_refl) ].
    rewrite (ov_in _ _ _ _ _ _ _ W) in Ne. change (Plt b (Mem.nextblock g)) in V.
    assert (Pm : Mem.perm m b z Cur Readable)
      by exact (proj1 (proj2 ni_safe b z Cur Readable (Plt_Ple_trans _ _ _ V Hle)) Pr).
    rewrite (Mem.unchanged_on_contents _ _ _ U b z (kw_win b z W) Pm) in *.
    exact (proj2 Ng b z V Pm Ne).
  Qed.

  Lemma vsym1 : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g1 x.
  Proof. exact vsym. Qed.

  Lemma cl_g1 : forall gp, closed_by gp g -> gp pool <> None ->
    (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' g1.
  Proof.
    intros gp Hcl _ Hsy. exists gp. split; [ intros b H; exact H | ].
    pose (S := fun b : block => gp b <> None).
    assert (HS : forall b, scr b -> S b) by (intros b (id & _ & Hs); exact (Hsy id b Hs)).
    assert (N : SpawnNv.NI S m m').
    { apply (HN S (fun x b _ Hs => Hsy x b Hs) HS). apply (rc_of S HS).
      - intros b Hb'. unfold S in Hb'. destruct (gp b) as [[b1 d] |] eqn:E; [ | contradiction ].
        exact (closed_valid_mapped _ _ _ _ _ Hcl E).
      - intros b ofs b' o' Hb' L. exact (closed_load gp g Mptr b _ _ Hcl Hb' L). }
    exact (ObjExit.nvB_closed S gp g g1 Hcl (nv_g1 S HS N) eq_refl (fun b H => H)).
  Qed.

  Lemma r7_g1 : forall b ofs b' o', SafeB b -> Mem.loadv Mptr g1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b'.
  Proof.
    pose proof HP as ((_ & _ & HM) & _).
    apply (BhvStep.closed_nvB SafeB SafeB g g1 (nv_g1 SafeB HSafeB_scr ni_safe) (fun b H => H)).
    - intros b Hb'. exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g HM b Hb').
    - intros b ofs b' o' Hb' L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' HM Hb' L).
  Qed.

  Lemma rings_g1 : OW.rings g1 pool la = Some (ObjRing.upd rs0 i (nth i rs0 [] ++ [k])).
  Proof. rewrite <- (t_rings g1 m' u_g1m vsym1). exact Hr1. Qed.
  Lemma spawned_g1 : SpawnOw.spawned_w G pool g1 k bsc.
  Proof. exact (t_spawned g1 m' u_g1m vsym1 k bsc k_kc Hsp). Qed.

  Lemma cat_g1 : SpawnOw.child_at G pool g g1 k c i.
  Proof.
    apply (SpawnOw.child_at_ext G pool g m'); [ reflexivity | | exact Hc ].
    symmetry. apply (tslot g1 m' u_g1m vsym1 Mint32 k OW.O_PARENT); [ | | left; exact k_kc ];
      unfold OW.O_PARENT; cbn [size_chunk]; lia.
  Qed.
  Lemma angv_g1 : forall a, In a OW.ANGV -> Mem.load Mint32 g1 pool (k * OW.OSZ + (136 + 4 * a)) = Some (Vint Int.zero).
  Proof.
    intros a Ha. rewrite <- (tslot g1 m' u_g1m vsym1 Mint32 k (136 + 4 * a)); [ exact (Hav a Ha) | | | left; exact k_kc ];
      unfold OW.ANGV in Ha; cbn [In size_chunk] in *; lia.
  Qed.

  (* ---- a slot off the free list ---- *)
  Section POP.
    Variable fs : list Z.
    Hypothesis Hwsp : SpawnPc.ws_ok ws = true.
    Hypothesis Er : rs0 = rs.
    Hypothesis Hfr : OW.free_list m pool fl = Some (k :: fs).
    Hypothesis Hfresh : SpawnOw.no_surf_at G pool m k.
    Hypothesis Hf1 : OW.free_list m' pool fl = Some fs.

    Lemma free_g : OW.free_list g pool fl = Some (k :: fs).
    Proof. rewrite <- (t_free g m Ug vsym). exact Hfr. Qed.
    Lemma nodup_g : NoDup (concat rs ++ k :: fs).
    Proof.
      pose proof HP as (_ & _ & _ & _ & _ & (pool' & la' & fl' & gol & gmo & sdp & gdi & rs' & fs' & S1 & S2 & S3 & _ & _ & _ & _ & C)).
      rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite Hf in S3. injection S3 as <-.
      pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R. rewrite rings_g in R. injection R as <-.
      pose proof (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C) as F. rewrite free_g in F. injection F as <-.
      exact (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)).
    Qed.
    Lemma k_new : ~ In k (concat rs0).
    Proof. rewrite Er. intros H. exact (SpawnOw.old_ne rs fs k nodup_g k H eq_refl). Qed.

    Theorem pobjc_pop : Pobjc g1.
    Proof.
      pose proof rings_g1 as R1. rewrite Er in R1.
      refine (SpawnPc.spawn_pobjc lp bm Hbm_sym bc0 oc0 SafeB Hbc_sym pool la fl bpg Hp Hl Hf Hb ws
                g g1 rs k fs i c bsc HP eq_refl pg1 u_gg1 cl_g1 r7_g1 rings_g Hk Hi cat_g1 Hbsc
                (t_gfx g1 m' u_g1m vsym1 Hg1) spawned_g1 (or_introl angv_g1) Hwsp free_g
                (t_fresh g m Ug vsym k Hfresh) R1 _).
      rewrite <- (t_free g1 m' u_g1m vsym1). exact Hf1.
    Qed.
  End POP.

  (* ---- the pool full: ring 12's head, unloaded first ---- *)
  Section EVICT.
    Variables (mm : mem) (l : list Z).
    Hypothesis Hlv : SpawnPc.ws_lv ws = true.
    Hypothesis Hsnd : forall b, ~ rgb lp ws b -> ~ LsContract.gblk G UnloadObj.ws_u b.
    Hypothesis E12 : nth 12%nat rs [] = k :: l.
    Hypothesis Er : rs0 = ObjRing.upd rs 12 l.
    Hypothesis Hfr : OW.free_list m pool fl = Some [].
    Hypothesis Pmm : forall b o p q, Plt b (Mem.nextblock m) -> (Mem.perm mm b o p q <-> Mem.perm m b o p q).
    Hypothesis Lmm : Ple (Mem.nextblock m) (Mem.nextblock mm).
    Hypothesis Umm : Mem.unchanged_on (UnloadSharp.USK pool la fl bpg (CapAudio.ak lp UnloadObj.ws_u) k) m mm.
    Hypothesis U2 : Mem.unchanged_on KW mm m'.
    Hypothesis Rmm : OW.rings mm pool la = Some rs0.
    Hypothesis Fmm : OW.free_list mm pool fl = Some [k].
    Hypothesis Gmm : OW.gfx_ok G pool mm.
    Hypothesis Zmm : Mem.load Mint16signed mm pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint Int.zero).
    Hypothesis Hf1 : OW.free_list m' pool fl = Some [].
    Hypothesis Ham : AudioInv.AudioInv G m'.

    Notation gm := (ov g mm pool (oc + 460) 42).

    Lemma pmm : forall b o p q, Plt b (Mem.nextblock g) -> (Mem.perm mm b o p q <-> Mem.perm g b o p q).
    Proof.
      intros b o p q V. rewrite <- (proj1 Ng b o p q V). exact (Pmm b o p q (Plt_Ple_trans _ _ _ V Hle)).
    Qed.
    Lemma u_gmm : Mem.unchanged_on Pfr gm mm.
    Proof.
      constructor.
      - exact (Ple_trans _ _ _ Hle Lmm).
      - intros b z p q _ V. exact (ov_perm g mm _ _ _ b z p q V).
      - intros b z HF _. symmetry. exact (ov_out _ _ _ _ _ _ _ (pfr_win b z HF)).
    Qed.
    Lemma u_ggm : Mem.unchanged_on (fun b z => UnloadSharp.USK pool la fl bpg (CapAudio.ak lp UnloadObj.ws_u) k b z /\ ~ rgb lp ws b) g gm.
    Proof.
      constructor.
      - apply Ple_refl.
      - intros b z p q _ V. rewrite (ov_perm g mm _ _ _ b z p q V). symmetry. exact (pmm b z p q V).
      - intros b z (HK & N) Pr. pose proof (Mem.perm_valid_block _ _ _ _ _ Pr) as V.
        destruct (win_dec pool (oc + 460) 42 b z) as [W | W]; [ exact (ov_in _ _ _ _ _ _ _ W) | ].
        rewrite (ov_out _ _ _ _ _ _ _ W).
        assert (Pm : Mem.perm m b z Cur Readable) by exact (proj2 (proj1 Ng b z Cur Readable V) Pr).
        rewrite (Mem.unchanged_on_contents _ _ _ Umm b z HK Pm).
        refine (Mem.unchanged_on_contents _ _ _ Ug b z _ Pr). split.
        + intros ->. apply N. exists BS._gCurBhvCommand. exact (conj Hcw Hbcc).
        + intros (E & R). apply W. split; [ exact E | ]. unfold OW.O_CMD, OW.O_STK in R. lia.
    Qed.
    Lemma u_gmg1 : Mem.unchanged_on KW gm g1.
    Proof.
      constructor.
      - apply Ple_refl.
      - intros b z p q _ V. rewrite (ov_perm g mm _ _ _ b z p q V), (ov_perm g m' _ _ _ b z p q V).
        rewrite (pmm b z p q V). symmetry. exact (pm b z p q V).
      - intros b z HK Pr. pose proof (Mem.perm_valid_block _ _ _ _ _ Pr) as V. change (Plt b (Mem.nextblock g)) in V.
        destruct (win_dec pool (oc + 460) 42 b z) as [W | W]; [ rewrite !(ov_in _ _ _ _ _ _ _ W); reflexivity | ].
        rewrite !(ov_out _ _ _ _ _ _ _ W). apply (Mem.unchanged_on_contents _ _ _ U2 b z HK).
        exact (proj1 (ov_perm g mm _ _ _ b z Cur Readable V) Pr).
    Qed.
    Lemma vsymm : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block gm x.
    Proof. exact vsym. Qed.

    Lemma aud_g1 : FfWorld.aud_w G g1.
    Proof.
      apply (proj2 (AudioInv.aud_w_eq G g1)). intros b ch z b' o Hb' L. apply (Ham b ch z b' o Hb').
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ u_g1m); [ | exact L ]. intros j _.
      destruct Hb' as (id & Hid & Hs). split.
      - intros ->. assert (E : id = BS._gCurBhvCommand) by (eapply Genv.genv_vars_inj; eassumption). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid.
      - intros (-> & _). assert (E : id = OLP._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid.
    Qed.

    Lemma k_new_e : ~ In k (concat rs0).
    Proof.
      intros H. pose proof Rmm as R.
      pose proof HP as (_ & _ & _ & _ & _ & (pool' & la' & fl' & gol & gmo & sdp & gdi & rs' & fs' & S1 & S2 & S3 & _ & _ & _ & _ & C)).
      rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite Hf in S3. injection S3 as <-.
      pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R'. rewrite rings_g in R'. injection R' as <-.
      pose proof (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) as Nd.
      assert (L12 : (12 < List.length rs)%nat).
      { rewrite (proj1 (proj1 (ObjRing.rings_iff pool g la rs (SNE _ _ _ _ Hp Hl eq_refl)) rings_g)). unfold OW.NLIST. lia. }
      rewrite Er in H. exact (UnloadOw.new_ne rs fs' [] l 12 k L12 E12 Nd k H eq_refl).
    Qed.

    Theorem pobjc_evict : Pobjc g1.
    Proof.
      pose proof rings_g1 as R1. rewrite Er in R1. pose proof Rmm as R2. rewrite Er in R2.
      refine (SpawnPc.evict_pobjc lp bm Hbm_sym bc0 oc0 SafeB Hbc_sym pool la fl bpg Hp Hl Hf Hb ws
                g g1 rs k i c bsc HP eq_refl pg1 u_gg1 cl_g1 r7_g1 rings_g Hk Hi cat_g1 Hbsc
                (t_gfx g1 m' u_g1m vsym1 Hg1) spawned_g1 (or_introl angv_g1) Hws Hlv aud_g1
                gm l _ E12 eq_refl u_ggm Hsnd u_gmg1 _ _ (t_gfx gm mm u_gmm vsymm Gmm) _ R1 _).
      - rewrite <- (t_free g m Ug vsym). exact Hfr.
      - rewrite <- (t_rings gm mm u_gmm vsymm). exact R2.
      - rewrite <- (t_free gm mm u_gmm vsymm). exact Fmm.
      - rewrite <- (tslot gm mm u_gmm vsymm Mint16signed k OW.O_FLAGS); [ exact Zmm | | | left; exact k_kc ];
          unfold OW.O_FLAGS; cbn [size_chunk]; lia.
      - rewrite <- (t_free g1 m' u_g1m vsym1). exact Hf1.
    Qed.
  End EVICT.

  (* what a ghost fact X must survive (ObjStep.xf_spawn) *)
  Definition xsp (X : mem -> Prop) : Prop := forall g g1 k i, Pobjc g -> Pobjc g1 -> OW.tsa G g1 = OW.tsa G g ->
    (i < OW.NLIST)%nat -> k <> kc ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> exists rs rs0, OW.rings g pool la = Some rs
       /\ popped rs rs0 k /\ ~ In k (concat rs0) /\ OW.rings g1 pool la = Some (ObjRing.upd rs0 i (nth i rs0 [] ++ [k]))) ->
    OW.sdyn G pool g1 k = 0 -> StepFree.sfr G g g1 ->
    (forall j, 0 <= j < OW.NSLOT -> j <> k -> OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    X g -> X g1.

  Lemma tsa_g1 : OW.tsa G g1 = OW.tsa G g.
  Proof.
    unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [x |] eqn:Hx; [ | reflexivity ].
    rewrite (Mem.load_unchanged_on_1 _ _ _ Mint32 x 0 u_gg1 (vsym _ _ Hx)); [ reflexivity | ].
    intros z _.
    split; [ split | split ].
    - intros [(E & _) | (E & _)]; [ exact (SNE _ _ _ _ Hx Hp eq_refl E) | exact (SNE _ _ _ _ Hx Hb eq_refl E) ].
    - intros [(E & _) | [E | E]];
        [ exact (SNE _ _ _ _ Hx Hp eq_refl E) | exact (SNE _ _ _ _ Hx Hl eq_refl E) | exact (SNE _ _ _ _ Hx Hf eq_refl E) ].
    - left. exact (SNE _ _ _ _ Hx Hp eq_refl).
    - intros (id & Hid & Hs). pose proof (proj1 (forallb_forall _ _) Hws2 id Hid) as A. cbv beta in A.
      assert (E : id = surface_load._gTimeStopState) by (eapply Genv.genv_vars_inj; eassumption).
      exact (SpawnPc.notin_ne _ _ A _ (or_introl eq_refl) (eq_sym E)).
  Qed.

  Lemma sfr_g1 : StepFree.sfr G g g1.
  Proof.
    apply (StepFree.sfr_unch lp bm g g1 _ (proj1 (proj2 HP)) u_gg1). intros b z _ K.
    pose proof (StepFree.kb_ne G _ _ Hp eq_refl b K) as Np. pose proof (StepFree.kb_ne G _ _ Hb eq_refl b K) as Nb.
    pose proof (StepFree.kb_ne G _ _ Hl eq_refl b K) as Nl. pose proof (StepFree.kb_ne G _ _ Hf eq_refl b K) as Nf.
    split; [ split | split ].
    - intros [(E & _) | (E & _)]; [ exact (Np E) | exact (Nb E) ].
    - intros [(E & _) | [E | E]]; [ exact (Np E) | exact (Nl E) | exact (Nf E) ].
    - left. exact Np.
    - intros (id & Hid & Hs). refine (StepFree.kb_ne G id b Hs _ b K eq_refl).
      pose proof (proj1 (forallb_forall _ _) Hws2 id Hid) as A. cbv beta in A.
      pose proof (proj1 (forallb_forall _ _) Hws id Hid) as B. cbv beta in B.
      apply andb_prop in B as [B _]. apply andb_prop in B as [B _]. apply andb_prop in B as [B _].
      destruct (existsb (Pos.eqb id) StepFree.sfr_ids) eqn:E; [ exfalso | reflexivity ].
      apply existsb_exists in E as (y & Hy & E). apply Pos.eqb_eq in E. subst y.
      destruct Hy as [E | Hy]; [ exact (SpawnPc.notin_ne _ _ A _ (or_intror (or_intror (or_introl eq_refl))) E) | ].
      refine (SpawnPc.notin_ne _ _ B id _ eq_refl). unfold RenderKeep.core_ids. apply in_or_app. left. exact Hy.
  Qed.

  Lemma sdyn_g1 : OW.sdyn G pool g1 k = 0.
  Proof.
    pose proof spawned_g1 as (L & _). pose proof Hc as ((_ & _ & _ & Np & _) & _).
    unfold OW.sdyn.
    rewrite (SpawnOw.runs_child G pool g1 k c bsc OW.BOXS Hbsc L), (SpawnOw.runs_child G pool g1 k c bsc OW.LIDS Hbsc L); [ reflexivity | | ];
      intros <-; apply Np; unfold SpawnOw.pins1; cbn [In]; SpawnOw.inl.
  Qed.

  Definition ghost_out : Prop := exists g1, Pobjc g1 /\ Mem.nextblock g1 = Mem.nextblock g
    /\ Mem.unchanged_on Pfr g1 m' /\ BhvStep.nvB scr g1 m'
    /\ Mem.unchanged_on (win pool (oc + 460) 42) g g1
    /\ forall X, xsp X -> X g -> X g1.
  Lemma ghost_of : Pobjc g1 -> popped rs rs0 k -> ~ In k (concat rs0) -> ghost_out.
  Proof.
    intros HP1 Hpop Hnew.
    exists g1. split; [ exact HP1 | split; [ reflexivity | split; [ exact u_g1m | split; [ exact nv_g1m | split; [ exact win_gg1 | ] ] ] ] ].
    intros X HX. apply (HX g g1 k i HP HP1 tsa_g1 Hi k_kc); [ | exact sdyn_g1 | exact sfr_g1 | ].
    - intros la' Hl'. rewrite Hl in Hl'. injection Hl' as <-. exists rs, rs0. exact (conj rings_g (conj Hpop (conj Hnew rings_g1))).
    - intros j Hj Ne. unfold OW.ld32. rewrite !CM.load_eq.
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ u_gg1 (vsym _ _ Hp)).
      intros z Hz. apply (kw_slot j z Hj Ne). unfold OW.O_CMD in Hz. cbn [size_chunk] in Hz. lia.
  Qed.
End SR.

(* the two theorems, in the row's terms: took says where slot k came from *)
(* over arbitrary lists: with the concrete one in the goal, Qed recomputes it *)
Lemma ws_app : forall a b, SpawnPc.ws_ok a = true -> SpawnPc.ws_ok1 b = true -> SpawnPc.ws_lv b = true ->
  SpawnPc.ws_ok1 (a ++ b) = true /\ SpawnPc.ws_lv (a ++ b) = true.
Proof.
  intros a b H A B. unfold SpawnPc.ws_ok in H. apply andb_prop in H as [C D].
  unfold SpawnPc.ws_ok1, SpawnPc.ws_lv in *. rewrite !forallb_app, C, A, B. split; [ reflexivity | ].
  rewrite andb_true_r. apply forallb_forall. intros x Hx. rewrite (proj1 (forallb_forall _ _) D x Hx). reflexivity.
Qed.

Section TK.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Notation scr := (BhvStep.scr_b lp).
  Variables (pool bcc la fl bpg : block) (kc : Z).
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation oc := (kc * OW.OSZ).
  Notation Pfr := (BhvStep.Pfr pool oc bcc).
  Variable ws : list ident.
  Hypothesis Hws : SpawnPc.ws_ok ws = true.
  Hypothesis Hws2 : ws_ok2 ws = true.
  Hypothesis Hcw : In BS._gCurBhvCommand ws.
  Hypothesis Hwu : forallb (fun x => negb (existsb (Pos.eqb x) LsContract.ls_ids)) ws = true.

  Theorem took_ghost_w : forall g m m1 m', Pobjc g -> Ple (Mem.nextblock g) (Mem.nextblock m) ->
    Mem.unchanged_on Pfr g m -> BhvStep.nvB scr g m ->
    (exists b o, scr b /\ Mem.load Mint32 m bcc 0 = Some (Vptr b o)) ->
    (forall S : block -> Prop, (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
      (forall b, scr b -> S b) ->
      SpawnNv.RC lp S m -> SpawnNv.NI S m m') ->
    forall rs fs rs1 k fs1 i c bsc, FullPool.took lp pool la fl bpg m rs fs m1 rs1 k fs1 ->
    Mem.unchanged_on (KW lp pool la fl bpg ws k) m1 m' ->
    OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some fs -> k <> kc -> 0 <= k < OW.NSLOT ->
    (i < OW.NLIST)%nat -> SpawnOw.child_at G pool g m' k c i -> Genv.find_symbol G c = Some bsc ->
    (fs = k :: fs1 -> SpawnOw.no_surf_at G pool m k) ->
    OW.rings m' pool la = Some (ObjRing.upd rs1 i (nth i rs1 [] ++ [k])) -> OW.free_list m' pool fl = Some fs1 ->
    OW.gfx_ok G pool m' -> SpawnOw.spawned_w G pool m' k bsc ->
    (forall a, In a OW.ANGV -> Mem.load Mint32 m' pool (k * OW.OSZ + (136 + 4 * a)) = Some (Vint Int.zero)) ->
    ghost_out lp bm bc0 oc0 SafeB pool bcc kc g m'.
  Proof.
    intros g m m1 m' HP Hle Ug Ng Hcur HN rs fs rs1 k fs1 i c bsc Tk U Hr Hfl Nk Hk Hi Hc Hbsc Hfresh Hr1 Hf1 Hg1 Hsp Hav.
    pose proof (FullPool.took_unch lp pool la fl bpg m rs fs m1 rs1 k fs1 Tk) as U0.
    destruct Tk as [(Ef & -> & ->) | (-> & -> & (l & t & r0 & E12 & Er & Hev & R1 & F1 & G1 & A1 & Z1 & U1))].
    - subst fs. pose proof Hws as Hw1. unfold SpawnPc.ws_ok in Hw1. apply andb_prop in Hw1 as [Hw1 _].
      eapply ghost_of with (m := m) (ws := ws) (k := k) (rs := rs) (rs0 := rs); try eassumption; [ | left; reflexivity | ].
      + eapply pobjc_pop; try eassumption; [ reflexivity | exact (Hfresh eq_refl) ].
      + eapply k_new; try eassumption. reflexivity.
    - set (wsu := ws ++ UnloadObj.ws_u).
      assert (Su : forall b, ~ rgb lp wsu b -> ~ rgb lp ws b /\ ~ LsContract.gblk G UnloadObj.ws_u b).
      { intros b N. split; intros (id & Hid & Hs); apply N; exists id; (split; [ apply in_or_app; auto | exact Hs ]). }
      assert (Hw : SpawnPc.ws_ok1 wsu = true /\ SpawnPc.ws_lv wsu = true).
      { pose proof SpawnPc.wsu_ok as (A & B). exact (ws_app ws UnloadObj.ws_u Hws A B). }
      destruct Hw as (Hw1 & Hlv).
      assert (Hw2 : ws_ok2 wsu = true).
      { unfold wsu, ws_ok2 in *. rewrite forallb_app, Hws2. vm_compute. reflexivity. }
      assert (Hcw' : In BS._gCurBhvCommand wsu) by (apply in_or_app; left; exact Hcw).
      assert (U1' : Mem.unchanged_on (KW lp pool la fl bpg wsu k) m1 m').
      { apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z (B1 & B2 & B3) _.
        exact (conj B1 (conj B2 (proj1 (Su b B3)))). }
      assert (Uc : Mem.unchanged_on (KW lp pool la fl bpg wsu k) m m').
      { refine (Mem.unchanged_on_trans _ _ _ _ _ U1'). apply (Mem.unchanged_on_implies _ _ _ _ U0).
        intros b z (B1 & B2 & B3) _. exact (conj B1 (conj B2 (proj2 (Su b B3)))). }
      pose proof (UnloadPc.PS_uo lp H12 m _ t m1 r0 Hev) as (NB & PP & _).
      assert (A' : AudioInv.AudioInv G m').
      { intros b ch z b' o Hb' L. apply (A1 b ch z b' o Hb'). rewrite <- L. symmetry.
        destruct Hb' as (id & Hid & Hs).
        assert (V1 : Plt b (Mem.nextblock m1)).
        { refine (Plt_Ple_trans _ _ _ (Plt_Ple_trans _ _ _ _ Hle) NB).
          exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id b HP Hs). }
        apply (Mem.load_unchanged_on_1 _ _ _ ch b z U V1).
        assert (Nx : forall x y, Genv.find_symbol G x = Some y -> existsb (Pos.eqb x) LsContract.ls_ids = false -> b <> y).
        { intros x y Hx Hn ->. assert (E : x = id) by (eapply Genv.genv_vars_inj; eassumption). subst x.
          assert (T : existsb (Pos.eqb id) LsContract.ls_ids = true)
            by (apply existsb_exists; exists id; split; [ exact Hid | apply Pos.eqb_refl ]). congruence. }
        pose proof (Nx _ _ Hp ltac:(vm_compute; reflexivity)) as N1. pose proof (Nx _ _ Hl ltac:(vm_compute; reflexivity)) as N2.
        pose proof (Nx _ _ Hf ltac:(vm_compute; reflexivity)) as N3. pose proof (Nx _ _ Hb ltac:(vm_compute; reflexivity)) as N4.
        intros j _. split; [ split | split; [ left; exact N1 | ] ].
        - intros [(E & _) | (E & _)]; [ exact (N1 E) | exact (N4 E) ].
        - intros [(E & _) | [E | E]]; [ exact (N1 E) | exact (N2 E) | exact (N3 E) ].
        - intros (x & Hx & Hsx). pose proof (proj1 (forallb_forall _ _) Hwu x Hx) as Q. cbv beta in Q. apply negb_true_iff in Q.
          exact (Nx x b Hsx Q eq_refl). }
      assert (Pm1 : forall b o p q, Plt b (Mem.nextblock m) -> (Mem.perm m1 b o p q <-> Mem.perm m b o p q))
        by (intros b o p q V; exact (iff_sym (PP b o p q V))).
      eapply ghost_of with (m := m) (ws := wsu) (k := k) (rs := rs) (rs0 := rs1); try eassumption;
        [ | right; exists l; exact (conj E12 Er) | ].
      + eapply pobjc_evict with (mm := m1) (l := l); try eassumption. intros b N. exact (proj2 (Su b N)).
      + eapply k_new_e with (mm := m1) (l := l); eassumption.
  Qed.
  Theorem took_ghost : forall g m m1 m', Pobjc g -> Ple (Mem.nextblock g) (Mem.nextblock m) ->
    Mem.unchanged_on Pfr g m -> BhvStep.nvB scr g m ->
    (exists b o, scr b /\ Mem.load Mint32 m bcc 0 = Some (Vptr b o)) ->
    (forall S : block -> Prop, (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
      (forall b, scr b -> S b) ->
      SpawnNv.RC lp S m -> SpawnNv.NI S m m') ->
    forall rs fs rs1 k fs1 i c bsc, FullPool.took lp pool la fl bpg m rs fs m1 rs1 k fs1 ->
    Mem.unchanged_on (KW lp pool la fl bpg ws k) m1 m' ->
    OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some fs -> k <> kc -> 0 <= k < OW.NSLOT ->
    (i < OW.NLIST)%nat -> SpawnOw.child_at G pool g m' k c i -> Genv.find_symbol G c = Some bsc ->
    (fs = k :: fs1 -> SpawnOw.no_surf_at G pool m k) ->
    OW.rings m' pool la = Some (ObjRing.upd rs1 i (nth i rs1 [] ++ [k])) -> OW.free_list m' pool fl = Some fs1 ->
    OW.gfx_ok G pool m' -> SpawnOw.spawned pool m' k bsc ->
    (forall a, In a OW.ANGV -> Mem.load Mint32 m' pool (k * OW.OSZ + (136 + 4 * a)) = Some (Vint Int.zero)) ->
    ghost_out lp bm bc0 oc0 SafeB pool bcc kc g m'.
  Proof.
    intros g m m1 m' HP Hle Ug Ng Hcur HN rs fs rs1 k fs1 i c bsc Tk U Hr Hfl Nk Hk Hi Hc Hbsc Hfresh Hr1 Hf1 Hg1 Hsp Hav.
    refine (took_ghost_w g m m1 m' HP Hle Ug Ng Hcur HN rs fs rs1 k fs1 i c bsc Tk U Hr Hfl Nk Hk Hi Hc Hbsc Hfresh Hr1 Hf1 Hg1 _ Hav).
    pose proof Hc as ((_ & Ib & _ & Np & _) & _). exact (SpawnOw.spawned_weak G pool m' k c bsc Ib Np Hbsc Hsp).
  Qed.
End TK.

(* ---------------------------------------------------------------------- *)
(* 4. The two script commands                                              *)
(* ---------------------------------------------------------------------- *)
(* the live scripts' children, computed over the VM table *)
Definition sc_chk (live : list ident) (tab : list vst) (chk : ident -> nat -> bool) : bool :=
  forallb (fun st => implb ((opc st =? 28) && existsb (Pos.eqb (v_s st)) live)
    match nth_error (words (v_s st)) (v_i st + 2) with
    | Some (Init_addrof c _) => match nth_error (words c) 0 with
        | Some (Init_int32 n) => chk c (Z.to_nat (ObjMake.bhv_list n)) | _ => false end
    | _ => false end) tab.
Lemma sc_chk_ok : sc_chk OW.live_bhvs vm_tab
  (child_okt OW.live_bhvs OW.bhv_ids SpawnOw.pinned_scripts ObjCensus.live12 vm_tab) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma sc_chk_st : forall live tab chk, sc_chk live tab chk = true ->
  forall st w c n, In st tab -> In (v_s st) live -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 28 ->
  nth_error (words (v_s st)) (v_i st + 2) = Some (Init_addrof c Ptrofs.zero) ->
  nth_error (words c) 0 = Some (Init_int32 n) -> chk c (Z.to_nat (ObjMake.bhv_list n)) = true.
Proof.
  intros live tab chk A st w c n Hst Hlv Hw Ho Hc Hn. pose proof (proj1 (forallb_forall _ _) A st Hst) as B. cbv beta in B.
  assert (T : existsb (Pos.eqb (v_s st)) live = true)
    by (apply existsb_exists; exists (v_s st); split; [ exact Hlv | apply Pos.eqb_refl ]).
  unfold opc, w0 in B. rewrite Hw, Ho, T, Hc, Hn in B. exact B.
Qed.

(* SPAWN_WATER_DROPLET: no live script runs it (ObjWorld.water_cut) *)
Definition wd_chk (live : list ident) (tab : list vst) : bool :=
  forallb (fun st => negb ((opc st =? 55) && existsb (Pos.eqb (v_s st)) live)) tab.
Lemma wd_chk_ok : wd_chk OW.live_bhvs vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wd_dead : forall live tab, wd_chk live tab = true ->
  forall st w, In st tab -> In (v_s st) live -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 55 -> False.
Proof.
  intros live tab A st w Hst Hlv Hw Ho. pose proof (proj1 (forallb_forall _ _) A st Hst) as B. cbv beta in B.
  assert (T : existsb (Pos.eqb (v_s st)) live = true)
    by (apply existsb_exists; exists (v_s st); split; [ exact Hlv | apply Pos.eqb_refl ]).
  unfold opc, w0 in B. rewrite Hw, Ho, T in B. discriminate B.
Qed.
(* both rows of the command, for any invariant *)
Theorem wd_k : forall lp pool oc bcc sb st0 INV, BhvStep.wd_keep lp pool oc bcc sb INV (ObjFamily.Qfam (v_s st0)).
Proof.
  intros lp pool oc bcc sb st0 INV m st w la fl bpg bwd n rs k fs t vr m' _ Hst HQ Hw Ho.
  exfalso. exact (wd_dead _ _ wd_chk_ok st w Hst (ObjFamily.Qfam_live _ _ HQ) Hw Ho).
Qed.
Theorem wd_free_k : forall lp pool st0 INV, BhvStep.wd_free lp pool INV (ObjFamily.Qfam (v_s st0)).
Proof.
  intros lp pool st0 INV m st w fl fs _ Hst HQ Hw Ho.
  exfalso. exact (wd_dead _ _ wd_chk_ok st w Hst (ObjFamily.Qfam_live _ _ HQ) Hw Ho).
Qed.

(* the cannon spawns its barrel before its SET_HOME *)
Lemma can7_ok : forallb (fun st => implb ((opc st =? 28) || (opc st =? 55))
    (negb (Pos.eqb (v_s st) OW.CANS && Nat.leb 7 (v_i st)))) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma can7 : forall st w op, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = op ->
  op = 28 \/ op = 55 -> v_s st = OW.CANS -> (7 <= v_i st)%nat -> False.
Proof.
  intros st w op Hst Hw Ho Hop Ec Hge. pose proof (proj1 (forallb_forall _ _) can7_ok st Hst) as A. cbv beta in A.
  unfold opc, w0 in A. rewrite Hw, Ho, Ec, Pos.eqb_refl, (proj2 (Nat.leb_le _ _) Hge) in A.
  destruct Hop as [-> | ->]; discriminate A.
Qed.

(* one cell's fact survives create_object's later stores (ObjCreate.fx's
   walker over the real bodies: no store hits the cell, decided by vm on
   the statement alone; vm on the fact lists themselves would compare open
   values in ObjCreate.inter) *)
Definition kp (c : memory_chunk) (dd d n : Z) : bool := ObjCreate.disj d n (c, dd, ObjCreate.SSelf).

Lemma kill_y : forall c dd s d n F, kp c dd d n = true -> In (c, dd, s) F -> In (c, dd, s) (ObjCreate.kill d n F).
Proof. intros c dd s d n F H Hin. apply filter_In. split; [ exact Hin | exact H ]. Qed.

Lemma fact_eqb_refl : forall x, ObjCreate.fact_eqb x x = true.
Proof.
  intros [[c d] s]. unfold ObjCreate.fact_eqb. destruct (chunk_eq c c) as [_ | N]; [ | contradiction ].
  rewrite Z.eqb_refl. cbn [andb]. unfold ObjCreate.sv_eqb. destruct s as [v |]; [ | reflexivity ].
  destruct (Val.eq v v) as [_ | N]; [ reflexivity | contradiction ].
Qed.

Lemma inter_y : forall F H y, In y F -> In y H -> In y (ObjCreate.inter F H).
Proof.
  intros F H y H1 H2. apply filter_In. split; [ exact H1 | ].
  apply existsb_exists. exists y. split; [ exact H2 | apply fact_eqb_refl ].
Qed.

Fixpoint offy (ce : composite_env) (x : ident) (c : memory_chunk) (dd : Z) (s : statement) : bool :=
  match s with
  | Sassign l _ =>
      match ObjSelf.lad ce [x] l, access_mode (typeof l) with
      | Some d, By_value ch => kp c dd d (size_chunk ch)
      | _, _ => true
      end
  | Ssequence a b | Sifthenelse _ a b => offy ce x c dd a && offy ce x c dd b
  | _ => true
  end.

Lemma fx_y : forall ce x c dd v s F F', offy ce x c dd s = true -> ObjCreate.fx ce x s F = Some F' ->
  In (c, dd, v) F -> In (c, dd, v) F'.
Proof.
  intros ce x c dd v s. induction s; intros F F' O H Hin; cbn [ObjCreate.fx offy] in O, H; try discriminate H.
  - injection H as <-. exact Hin.
  - destruct (ObjSelf.lad ce [x] e) as [d |]; [ | discriminate H ].
    destruct (access_mode (typeof e)) as [ch | | |]; try discriminate H.
    destruct (ObjCreate.wr_ok d (size_chunk ch)); [ | discriminate H ]. injection H as <-.
    destruct (ObjCreate.sval x e0 (typeof e) ch); [ right | ]; exact (kill_y _ _ _ _ _ _ O Hin).
  - destruct (Pos.eqb i x); [ discriminate H | injection H as <-; exact Hin ].
  - apply andb_prop in O as (O1 & O2).
    destruct (ObjCreate.fx ce x s1 F) as [F1 |] eqn:E1; [ | discriminate H ].
    exact (IHs2 F1 F' O2 H (IHs1 F F1 O1 E1 Hin)).
  - apply andb_prop in O as (O1 & O2).
    destruct (ObjCreate.fx ce x s1 F) as [F1 |] eqn:E1; [ | discriminate H ].
    destruct (ObjCreate.fx ce x s2 F) as [F2 |] eqn:E2; [ | discriminate H ]. injection H as <-.
    exact (inter_y _ _ _ (IHs1 F F1 O1 E1 Hin) (IHs2 F F2 O2 E2 Hin)).
Qed.

(* the later stores' offsets: the parent-cell stores' neighbours, geo's, the
   two copies' *)
Definition kp3 (c : memory_chunk) (dd : Z) : bool :=
  kp c dd ObjOrigin.D_AI 1 && kp c dd ObjOrigin.D_AAI 1
  && (kp c dd ObjGeo.D_SC 12 && kp c dd ObjGeo.D_PS 12 && kp c dd ObjGeo.D_AN 12
      && offy ObjGeo.CEG graph_node._graphNode c dd ObjGeo.GTAIL
      && offy ObjCopy.CEH object_helpers._dst c dd (fn_body object_helpers.f_obj_copy_pos)
      && offy ObjCopy.CEH object_helpers._dst c dd (fn_body object_helpers.f_obj_copy_angle)).
Definition kp4 (c : memory_chunk) (dd : Z) : bool :=
  kp3 c dd && kp c dd OW.O_PARENT 4 && kp c dd OW.O_FLAGS 2.

Lemma later_y : forall c dd v F0, kp3 c dd = true -> In (c, dd, v) F0 ->
  In (c, dd, v) (ObjCopy.cpa_facts (ObjGeo.geo_facts (ObjCreate.kill ObjOrigin.D_AAI 1 (ObjCreate.kill ObjOrigin.D_AI 1 F0)))).
Proof.
  intros c dd v F0 K H. unfold kp3 in K.
  apply andb_prop in K as [K K3]. apply andb_prop in K as [K1 K2].
  apply andb_prop in K3 as [K3 K8]. apply andb_prop in K3 as [K3 K7]. apply andb_prop in K3 as [K3 K6].
  apply andb_prop in K3 as [K3 K5]. apply andb_prop in K3 as [K3 K4].
  unfold ObjCopy.cpa_facts.
  refine (fx_y ObjCopy.CEH _ c dd v _ _ _ K8 (ObjCopy.cfx_ok _ _ ObjCopy.ca_some) _).
  refine (fx_y ObjCopy.CEH _ c dd v _ _ _ K7 (ObjCopy.cfx_ok _ _ ObjCopy.cp_some) _).
  unfold ObjGeo.geo_facts. refine (fx_y ObjGeo.CEG _ c dd v _ _ _ K6 (ObjGeo.ffx_ok _) _).
  apply kill_y; [ exact K5 | ]. apply kill_y; [ exact K4 | ]. apply kill_y; [ exact K3 | ].
  apply kill_y; [ exact K2 | ]. apply kill_y; [ exact K1 | ]. exact H.
Qed.

Lemma create_y : forall c dd v l bv pv, kp4 c dd = true -> In (c, dd, v) (ObjMake.cf0 bv) ->
  In (c, dd, v) (ObjCopy.cpa_facts (ObjOrigin.origin_facts l bv pv)).
Proof.
  intros c dd v l bv pv K H. unfold kp4 in K. apply andb_prop in K as [K K2]. apply andb_prop in K as [K K1].
  unfold ObjOrigin.origin_facts. apply later_y; [ exact K | ]. right. apply kill_y; [ exact K1 | ].
  unfold ObjMake.create_facts. destruct (Z.eqb l 12); [ right; apply kill_y; [ exact K2 | exact H ] | exact H ].
Qed.

Lemma alloc_y : forall c dd v l bv pv,
  kp4 c dd && kp c dd OW.O_CMD 4 && kp c dd OW.O_BHV 4
    && existsb (ObjCreate.fact_eqb (c, dd, v)) ObjCreate.alloc_facts = true ->
  In (c, dd, v) (ObjCopy.cpa_facts (ObjOrigin.origin_facts l bv pv)).
Proof.
  intros c dd v l bv pv K. apply andb_prop in K as [K A]. apply andb_prop in K as [K K2]. apply andb_prop in K as [K K1].
  apply create_y; [ exact K | ]. exact (ObjMake.cf_gen bv _ _ (ObjMake.inb_ok _ _ A) K1 K2).
Qed.

Definition fcells (F : list ObjCreate.fact) (bv pv : val) : Prop :=
  In (Mint32, OW.O_CMD, ObjCreate.SC bv) F /\ In (Mint32, OW.O_SIDX, ObjCreate.SC (Vint Int.zero)) F
  /\ In (Mint32, OW.O_BHV, ObjCreate.SC bv) F /\ In (Mint32, O_INTERACT_TYPE, ObjCreate.SC (Vint Int.zero)) F
  /\ In (Mint16signed, OW.O_RTYPE, ObjCreate.SC (Vint Int.zero)) F
  /\ In (Mint16signed, OW.O_NCOLL, ObjCreate.SC (Vint Int.zero)) F
  /\ In (Mint32, OW.O_PARENT, ObjCreate.SC pv) F
  /\ In (Mint32, (136 + 4 * 35), ObjCreate.SC (Vint Int.zero)) F
  /\ In (Mint32, (136 + 4 * 36), ObjCreate.SC (Vint Int.zero)) F
  /\ In (Mint32, (136 + 4 * 37), ObjCreate.SC (Vint Int.zero)) F.

Lemma sc_cells : forall l bv pv, fcells (ObjCopy.cpa_facts (ObjOrigin.origin_facts l bv pv)) bv pv.
Proof.
  intros l bv pv. unfold fcells.
  (* syntactic split: apply conj would unfold In over the whole fact list *)
  repeat match goal with |- _ /\ _ => refine (conj _ _) end;
    lazymatch goal with
    | |- In (_, OW.O_CMD, _) _ =>
        apply create_y; [ vm_compute; reflexivity | right; apply kill_y; [ vm_compute; reflexivity | left; reflexivity ] ]
    | |- In (_, OW.O_BHV, _) _ => apply create_y; [ vm_compute; reflexivity | left; reflexivity ]
    | |- In (_, OW.O_PARENT, _) _ => apply later_y; [ vm_compute; reflexivity | left; reflexivity ]
    | |- _ => apply alloc_y; vm_compute; reflexivity
    end.
Qed.
Lemma it0 : In 0 wmotr_interact_types.
Proof.
  assert (A : existsb (Z.eqb 0) wmotr_interact_types = true) by (vm_compute; reflexivity).
  apply existsb_exists in A as (x & Hx & E). apply Z.eqb_eq in E. subst x. exact Hx.
Qed.

(* the facts give the child's shape: any spawn site with fcells *)
Lemma cells_spawned : forall m pool k kc bsc F, 0 <= kc < OW.NSLOT ->
  fcells F (Vptr bsc Ptrofs.zero) (OW.slot_v pool kc) ->
  ObjCreate.facts m pool (k * OW.OSZ) (OW.slot_v pool k) F ->
  SpawnOw.spawned pool m k bsc
  /\ forall a, In a OW.ANGV -> Mem.load Mint32 m pool (k * OW.OSZ + (136 + 4 * a)) = Some (Vint Int.zero).
Proof.
  intros m pool k kc bsc F Hkc (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10) HF.
  assert (T : forall ch d v, In (ch, d, ObjCreate.SC v) F -> Mem.load ch m pool (k * OW.OSZ + d) = Some v)
    by (intros ch d v L; exact (HF ch d _ L)).
  split.
  - split; [ exact (T _ _ _ C1) | split; [ exact (T _ _ _ C2) | split; [ exact (T _ _ _ C3) | split; [ | split; [ exact (T _ _ _ C5) | split; [ exact (T _ _ _ C6) | ] ] ] ] ] ].
    + exists Int.zero. split; [ exact (T _ _ _ C4) | ]. rewrite Int.unsigned_zero.
      split; [ exact it0 | split; [ | split ]; vm_compute; discriminate ].
    + exists kc. exact (conj Hkc (T _ _ _ C7)).
  - intros a [<- | [<- | [<- | []]]]; [ exact (T _ _ _ C8) | exact (T _ _ _ C9) | exact (T _ _ _ C10) ].
Qed.
Lemma cells_parent : forall m pool k kc bsc F, fcells F (Vptr bsc Ptrofs.zero) (OW.slot_v pool kc) ->
  ObjCreate.facts m pool (k * OW.OSZ) (OW.slot_v pool k) F ->
  Mem.load Mint32 m pool (k * OW.OSZ + OW.O_PARENT) = Some (OW.slot_v pool kc).
Proof. intros m pool k kc bsc F (_ & _ & _ & _ & _ & _ & C7 & _) HF. exact (HF _ _ _ C7). Qed.

Section ROWS.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).

  Variables (go pool bcc sb : block) (kc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hsb : Genv.find_symbol G BS._gRandomSeed16 = Some sb.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation oc := (kc * OW.OSZ).
  Notation Vo := (BhvStep.Vo lp pool oc).
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation Qk := (ObjFamily.Qfam (v_s st0)).
  Notation HL := (ObjInv.HLk st0 pool oc).
  Notation GP := (ObjRows.GP lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation GR := (ObjRows.GR lp pool oc bcc nb0).
  Notation okA := (ObjInv.okA st0).
  Hypothesis HXs : xsp lp bm bc0 oc0 SafeB pool kc X.
  (* the ghost fact lists the running slot *)
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In kc (concat rs).
  (* the start state reads the cursor window only (ObjStep.vo_unch) *)
  Hypothesis HVo : forall g g1, Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) g g1 ->
    Vo g st0 -> Vo g1 st0.

  Definition ws2 : list ident := [BS._gCurBhvCommand; BS._gRandomSeed16].

  (* at a spawning command the step's ghost is the ordinary one: outside the
     pole window; a cannon runs it before word 7 only *)
  Lemma ghost_28 : forall m st w op, op = 28 \/ op = 55 ->
    INV st m -> In st vm_tab -> Qk st -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = op ->
    exists g, (okA st /\ GP g) /\ Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on (BhvStep.Pfr pool oc bcc) g m
      /\ BhvStep.nvB (BhvStep.scr_b lp) g m.
  Proof.
    intros m st w op Hop (Hn & Hcu & Hcp & Hhl & g & HGs & Hgn & Ug & NV) Hst HQ Hw Ho.
    assert (Nc : v_s st0 = OW.CANS -> (7 <= v_i st)%nat -> False).
    { intros E Hge. apply (can7 st w op Hst Hw Ho Hop); [ | exact Hge ].
      exact (proj2 (ObjFamily.Qfam_id2 (v_s st0) st OW.CANS ltac:(right; left; reflexivity) HQ) E). }
    exists g. split; [ | exact (conj Hgn (conj Ug NV)) ].
    destruct HGs as [HG | [(Hwp & _) | [(Ec & Es & _) | [(Ec & Hr8 & _) | (Ec & Es & E14 & _)]]]].
    - exact HG.
    - exfalso. exact (ObjInv.W_not st w _ Hst Hwp Hw Ho ltac:(lia) ltac:(lia) ltac:(lia)).
    - exfalso. apply (Nc Ec). rewrite Es. apply le_n.
    - exfalso. apply (Nc Ec). destruct Hr8 as (_ & H8 & _). lia.
    - exfalso. apply (Nc Ec). rewrite E14. lia.
  Qed.

  (* what an eviction needs at the command: the running object is not in
     ring 12 (no live12 script spawns: FullPool.spawner_not12), and the
     audio facts, both carried by the ghost *)
  Lemma pre_full : forall m st w op la rs, op = 28 \/ op = 55 ->
    INV st m -> In st vm_tab -> Qk st -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = op ->
    Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs ->
    ~ In kc (nth 12%nat rs []) /\ AudioInv.AudioInv G m /\ Ple (Genv.genv_next G) (Mem.nextblock m).
  Proof.
    intros m st w op la rs Hop HI Hst HQ Hw Ho Hl Hr.
    destruct (ghost_28 m st w op Hop HI Hst HQ Hw Ho) as (g & (_ & HP & HV & _) & Hgn & Ug & _).
    pose proof (Ple_trans _ _ _ Hgn (proj1 HI)) as Hle.
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hs)).
    pose proof HP as ((_ & _ & HM) & (_ & _ & _ & _ & _ & _ & Hlvl) & _ & _ & _ &
      (pool' & la' & fl & gol & gmo & sdp & gdi & rs' & fs' & S1 & S2 & S3 & _ & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R.
    rewrite <- (t_rings lp pool bcc la kc Hp Hbcc Hl g m Ug VS), Hr in R. injection R as <-.
    split; [ | split ].
    - intros H. destruct (OW.ow_dry12 _ _ _ _ _ _ _ _ _ _ _ _ C kc H) as (id & b & o & Hid & Hs & L).
      destruct HV as ((b' & Hb' & L') & _). rewrite L' in L. injection L as Eb _. subst b'.
      assert (E : v_s st0 = id) by (eapply Genv.genv_vars_inj; eassumption). subst id.
      apply (FullPool.spawner_not12 st Hst); [ unfold opc, w0; rewrite Hw, Ho; exact Hop | ].
      exact (proj2 (ObjFamily.Qfam_live12 _ _ HQ) Hid).
    - intros b ch z b' o Hb' L.
      apply (proj1 (AudioInv.aud_w_eq G g) (FfWorld.lvl_w_aud G g Hlvl) b ch z b' o Hb'). rewrite <- L. symmetry.
      destruct Hb' as (id & Hid & Hs). apply (Mem.load_unchanged_on_1 _ _ _ ch b z Ug (VS id b Hs)).
      intros j _. split.
      + intros ->. assert (E : id = BS._gCurBhvCommand) by (eapply Genv.genv_vars_inj; eassumption). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid.
      + intros (-> & _). assert (E : id = OLP._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid.
    - exact (Ple_trans _ _ _ (mwf_real_nextbound lp bm bc0 oc0 SafeB g HM) Hle).
  Qed.

  Lemma row_k : forall m st w op la fl bpg c bsc rs fs m1 rs1 k fs' i m' F,
    op = 28 \/ op = 55 ->
    INV st m -> In st vm_tab -> Qk st -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = op ->
    BhvStep.Vcmd lp bcc m (v_s st) (v_i st) ->
    (forall S : block -> Prop,
       (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
       SpawnNv.RC lp S m -> SpawnNv.NI S m m') ->
    (fs = k :: fs' -> SpawnOw.fresh G pool m rs k) ->
    Genv.find_symbol G OLP._gObjectListArray = Some la -> Genv.find_symbol G OLP._gFreeObjectList = Some fl ->
    Genv.find_symbol G area._gObjParentGraphNode = Some bpg ->
    child_ok c i = true -> (i < OW.NLIST)%nat -> Genv.find_symbol G c = Some bsc ->
    OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some fs ->
    FullPool.took lp pool la fl bpg m rs fs m1 rs1 k fs' -> 0 <= k < OW.NSLOT ->
    OW.rings m' pool la = Some (ObjRing.upd rs1 i (nth i rs1 [] ++ [k])) ->
    OW.free_list m' pool fl = Some fs' -> OW.gfx_ok G pool m' ->
    Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z
                                 /\ b <> bcc /\ b <> sb) m1 m' ->
    fcells F (Vptr bsc Ptrofs.zero) (Vptr pool (Ptrofs.repr oc)) ->
    ObjCreate.facts m' pool (k * OW.OSZ) (OW.slot_v pool k) F -> INV st m'.
  Proof.
    intros m st w op la fl bpg c bsc rs fs m1 rs1 k fs' i m' F Hop HI Hst HQ Hw Ho (bs & Hbs & Lcur) HN Hfr Hl Hf Hb Hch Hi Hbsc Hr Hfl Htk Hk
      Hr1 Hf1 Hg1 U HC HF.
    destruct (pre_full m st w op la rs Hop HI Hst HQ Hw Ho Hl Hr) as (N12 & _).
    destruct (ghost_28 m st w op Hop HI Hst HQ Hw Ho) as (g & HG & Hgn & Ug & NV).
    destruct HI as (Hn & Hcu & Hcp & Hhl & _).
    assert (Hh : HL st m').
    { apply (ObjInv.hl_same st0 pool oc st w m m' Hst HQ Hw); [ rewrite Ho; destruct Hop as [-> | ->]; reflexivity | exact Hhl ]. }
    destruct HG as (Hoa & HP & HV & HX).
    destruct (cells_spawned m' pool k kc bsc F Hkc HC HF) as (Hsp & Hav).
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hs)).
    assert (Hin : In kc (concat rs)).
    { apply (HXr g la rs HX Hl). rewrite <- Hr. symmetry. exact (t_rings lp pool bcc la kc Hp Hbcc Hl g m Ug VS). }
    assert (Nk : k <> kc).
    { intros ->. destruct Htk as [(E & _) | (_ & _ & (l & t0 & r0 & E & _))].
      - subst fs. pose proof HP as (_ & _ & _ & _ & _ & (pool' & la' & fl' & gol & gmo & sdp & gdi & rs' & fs0 & S1 & S2 & S3 & _ & _ & _ & _ & C)).
        rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite Hf in S3. injection S3 as <-.
        pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R.
        rewrite <- (t_rings lp pool bcc la kc Hp Hbcc Hl g m Ug VS), Hr in R. injection R as <-.
        pose proof (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C) as Fg.
        rewrite <- (t_free lp pool bcc fl kc Hp Hbcc Hf g m Ug VS), Hfl in Fg. injection Fg as <-.
        exact (SpawnOw.old_ne rs fs' kc (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) kc Hin eq_refl).
      - apply N12. rewrite E. left. reflexivity. }
    assert (Hws : SpawnPc.ws_ok ws2 = true) by exact SpawnPc.ws2_ok.
    assert (Hws2 : ws_ok2 ws2 = true) by (vm_compute; reflexivity).
    assert (NW : forall b, ~ rgb lp ws2 b -> b <> bcc /\ b <> sb).
    { intros b N. split; intros ->; apply N;
        [ exists BS._gCurBhvCommand; split; [ left; reflexivity | exact Hbcc ]
        | exists BS._gRandomSeed16; split; [ right; left; reflexivity | exact Hsb ] ]. }
    assert (U' : Mem.unchanged_on (KW lp pool la fl bpg ws2 k) m1 m').
    { apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z (A1 & A2 & A3) _.
      exact (conj A1 (conj A2 (NW b A3))). }
    assert (Hsc : exists b o, BhvStep.scr_b lp b /\ Mem.load Mint32 m bcc 0 = Some (Vptr b o)).
    { exists bs, (Ptrofs.repr (4 * Z.of_nat (v_i st))). split; [ exact (BhvStep.scr_b_st lp st bs Hst Hbs) | exact Lcur ]. }
    destruct (took_ghost lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs pool bcc la fl bpg kc
                Hp Hbcc Hl Hf Hb Hkc ws2 Hws Hws2 (or_introl eq_refl) ltac:(vm_compute; reflexivity)
               g m m1 m' HP (Ple_trans _ _ _ Hgn Hn) Ug NV Hsc (fun S HS _ => HN S HS)
                 rs fs rs1 k fs' i c bsc Htk U' Hr Hfl Nk Hk Hi (SpawnOw.child_at_cls G pool g m' k c i (child_ok_cls c i Hch)) Hbsc Hfr Hr1 Hf1 Hg1 Hsp Hav)
      as (g1 & HP1 & En & U1 & NV1 & Uw & KX).
    pose proof (FullPool.took_unch lp pool la fl bpg m rs fs m1 rs1 k fs' Htk) as U0.
    assert (Uc : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z
                   /\ (b <> bcc /\ b <> sb) /\ ~ LsContract.gblk G UnloadObj.ws_u b) m m').
    { refine (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_implies _ _ _ _ U0 _) (Mem.unchanged_on_implies _ _ _ _ U _));
        intros b z (A1 & A2 & A3 & A4) _; [ exact (conj A1 (conj A2 A4)) | exact (conj A1 (conj A2 A3)) ]. }
    assert (HG1 : GP g1).
    { split; [ exact HP1 | split; [ | exact (KX X HXs HX) ] ].
      apply (HVo g g1); [ | exact HV ].
      apply (Mem.unchanged_on_implies _ _ _ _ Uw). intros b o (E & R) _. split; [ exact E | ]. unfold OW.O_CMD in R. lia. }
    assert (HR1 : GR g1 m') by (split; [ rewrite En; exact Hgn | exact (conj U1 NV1) ]).
    assert (Lmm : Ple (Mem.nextblock m) (Mem.nextblock m')) by exact (Mem.unchanged_on_nextblock _ _ _ Uc).
    assert (Hc' : BhvStep.cur go pool oc m').
    { unfold BhvStep.cur in *. rewrite <- Hcu.
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Uc).
      - exact (Plt_Ple_trans _ _ _ (VS _ _ Hgo) (Ple_trans _ _ _ Hgn Hn)).
      - intros z _.
        split; [ split | split; [ left; exact (SNE lp _ _ _ _ Hgo Hp eq_refl) | split; [ split | ] ] ].
        + intros [(E & _) | (E & _)]; [ exact (SNE lp _ _ _ _ Hgo Hp eq_refl E) | exact (SNE lp _ _ _ _ Hgo Hb eq_refl E) ].
        + intros [(E & _) | [E | E]];
            [ exact (SNE lp _ _ _ _ Hgo Hp eq_refl E) | exact (SNE lp _ _ _ _ Hgo Hl eq_refl E) | exact (SNE lp _ _ _ _ Hgo Hf eq_refl E) ].
        + exact (SNE lp _ _ _ _ Hgo Hbcc eq_refl).
        + exact (SNE lp _ _ _ _ Hgo Hsb eq_refl).
        + exact (UnloadObj.gblk_not G UnloadObj.ws_u BS._gCurrentObject go Hgo ltac:(vm_compute; reflexivity)). }
    exact (ObjRows.inv_fin lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X st Hcp Hoa m m' g1 Hn Lmm Hc' HG1 HR1 Hh).
  Qed.

  Theorem sc_k : BhvStep.sc_keep lp pool oc bcc INV Qk.
  Proof.
    intros m st w la fl bpg c bsc n rs fs m1 rs1 k fs' t vr m' HI Hst HQ Hw Ho HV Hev Hfr Hl Hf Hb Hc2 Hbsc Hn0 Hr Hfl Htk Hk Hr1 Hf1 Hg1 U HF _.
    pose proof (sc_chk_st _ _ _ sc_chk_ok st w c n Hst (ObjFamily.Qfam_live _ _ HQ) Hw Ho Hc2 Hn0) as A.
    destruct (BhvStep.sc_w st w Hst Hw Ho) as (c' & n' & Hc2' & _ & Hn0' & H13 & _).
    rewrite Hc2 in Hc2'. injection Hc2' as <-. rewrite Hn0 in Hn0'. injection Hn0' as <-.
    refine (row_k m st w 28 la fl bpg c bsc rs fs m1 rs1 k fs' _ m' _ (or_introl eq_refl) HI Hst HQ Hw Ho HV _ Hfr Hl Hf Hb A _ Hbsc Hr Hfl Htk Hk
              Hr1 Hf1 Hg1 _ (sc_cells _ _ _) HF).
    - intros S HS HRC. exact (proj1 (SpawnNv.s2_hsc lp H12 S HS m m [] t m' vr Hev (Forall_nil _) HRC (SpawnNv.NI_refl S m))).
    - unfold OW.NLIST. lia.
    - apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z (A1 & A2 & A3 & _) _. exact (conj A1 (conj A2 A3)).
  Qed.
End ROWS.
