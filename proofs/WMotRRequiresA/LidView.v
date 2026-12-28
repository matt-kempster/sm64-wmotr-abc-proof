(* ======================================================================= *)
(* LidView.v -- what clause H reads (LidHold.rd_view) after the cannon lid's *)
(* own native, on the real linked program.                                   *)
(*   view_put    a step that keeps the cells H reads, apart from lid k0's,   *)
(*               turns the view v into put v l'                              *)
(*   loop_view   a real run of bhv_cannon_closed_loop: put v l1, l1's action *)
(*               and flags moved as lid_next says                            *)
(*   init_view   the same for bhv_cannon_closed_init (D0's removal)          *)
(*   tail_view   the same for cur_obj_update's timer step                    *)
(*   upd1_loop, upd1_init   together these are LidStep.upd1                  *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor area wmotr_level_data level_update camera behavior_script surface_load object_helpers behavior_actions surface_collision.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require FfWorld FullPool AudioInv RenderAnim SndXc UnloadObj LsContract ObjLoop.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf.
From SM64.Proofs.WMotRRequiresA Require LinkWalk.
From SM64.Proofs.WMotRRequiresA Require ListRel.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope opt_scope.

Local Opaque CM.load.
(* ---- 1. pure parts ---- *)
Lemma upd1_loop : forall u l l1 l2, l_off l2 = 32 -> l_off l <> 0 -> l_k l1 = l_k l -> l_k l2 = l_k l1 ->
  l_p l1 = l_p l -> l_t l1 = l_t l -> live l2 = live l1 -> (l_a l2, l_p l2, l_t l2) = tailc (l_a l1) (l_p l1) (l_t l1) ->
  match lid_next u (l_a l) (l_t l) with Some a' => live l1 = live l /\ l_a l1 = a' | None => live l1 = false /\ l_a l1 = 3 end ->
  upd1 u l l2.
Proof.
  intros u l l1 l2 O2 O K1 K2 P T V E H. split; [ congruence | split; [ exact O2 | ] ].
  replace (l_off l =? 0) with false by (symmetry; apply Z.eqb_neq; exact O). cbn [andb].
  destruct (lid_next u (l_a l) (l_t l)) as [a'|]; destruct H as (H1 & H2).
  - split; [ congruence | ]. rewrite E, P, T, H2. reflexivity.
  - split; [ congruence | ]. rewrite H2 in E. unfold tailc in E. destruct (3 =? l_p l1); injection E as -> _ _; reflexivity.
Qed.
(* from the script's first word, unlocked: init removes the lid, the loop
   finds action 3 and does nothing *)
Lemma upd1_init : forall l l1 l2, l_off l2 = 32 -> l_off l = 0 -> l_k l1 = l_k l -> l_k l2 = l_k l1 -> live l1 = false -> l_a l1 = 3 ->
  live l2 = live l1 -> (l_a l2, l_p l2, l_t l2) = tailc (l_a l1) (l_p l1) (l_t l1) -> upd1 true l l2.
Proof.
  intros l l1 l2 O2 O K1 K2 V A V2 E. split; [ congruence | split; [ exact O2 | ] ]. rewrite O. cbn [Z.eqb andb]. split; [ congruence | ].
  rewrite A in E. unfold tailc in E. destruct (3 =? l_p l1); injection E as -> _ _; reflexivity.
Qed.
Lemma lid_clk : forall v l, lid_ok v l = true -> live l = true -> exists c, clk (l_a l) (l_p l) (l_t l) = Some c.
Proof.
  intros v l H L. unfold lid_ok in H. destruct (v_unl v).
  - apply orb_prop in H as [H | H]; [ apply orb_prop in H as [H | H] | ].
    + unfold d0 in H. repeat (apply andb_prop in H as (H & ?)).
      repeat match goal with K : (_ =? 0) = true |- _ => apply Z.eqb_eq in K; rewrite K end. exists 0. reflexivity.
    + apply andb_prop in H as (H & _). apply gone_live in H. congruence.
    + unfold d2, lclk in H. rewrite L in H. apply andb_prop in H as (_ & H).
      destruct (clk (l_a l) (l_p l) (l_t l)) as [c|]; [ exists c; reflexivity | discriminate H ].
  - repeat (apply andb_prop in H as (H & ?)).
    repeat match goal with K : (_ =? 0) = true |- _ => apply Z.eqb_eq in K; rewrite K end. exists 0. reflexivity.
Qed.
Lemma opt_keep : forall {A} (f : option val -> option A) a b x, f None = None -> (forall v, a = Some v -> b = Some v) ->
  f a = Some x -> f b = Some x.
Proof. intros A f a b x N K H. destruct a as [v|]; [ rewrite (K v eq_refl); exact H | congruence ]. Qed.

(* THE BYTES OF THE MAIN POOL'S BLOCK A WALK WRITES: the spawn infos below the
   node pool, the node pool, the surface pool.  The main pool is one block
   (TRUST 3.6), and gCamera points into it too, so nothing here may ask for
   another block: FfWorld.cam_w keeps the camera off these ranges. *)
Definition PBW (PB : block) (no so : ptrofs) : reg := fun b z => b = PB /\
  (Ptrofs.unsigned no - SI_SPAN <= z < Ptrofs.unsigned no + 56000 \/ Ptrofs.unsigned so <= z < Ptrofs.unsigned so + 110400).
Section VIEW.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables pool la fl bpg gol bco gmo : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
(* the surface pools' block, which no symbol names *)
Variable PB : block.
Variables no so : ptrofs.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.

(* ---- 2. the kept cells ---- *)
Definition kp (P : reg) (m m' : mem) : Prop := forall ch b z v,
  (forall i, z <= i < z + size_chunk ch -> P b i) -> Mem.load ch m b z = Some v -> Mem.load ch m' b z = Some v.
Lemma kp_trans : forall P m1 m2 m3, kp P m1 m2 -> kp P m2 m3 -> kp P m1 m3.
Proof. intros P m1 m2 m3 A B ch b z v R L. exact (B ch b z v R (A ch b z v R L)). Qed.
Lemma kp_fr : forall (P F : reg) m m', fr F m m' -> (forall b z, P b z -> ~ F b z) -> kp P m m'.
Proof. intros P F m m' H D ch b z v R L. exact (fr_keep F m m' ch b z v H L (fun i Hi => D b i (R i Hi))). Qed.
Lemma kp_un : forall (P Q : reg) m m', Mem.unchanged_on Q m m' -> (forall b z, P b z -> Q b z) -> kp P m m'.
Proof. intros P Q m m' U D ch b z v R L. exact (Mem.load_unchanged_on _ _ _ _ _ _ _ U (fun i Hi => D b i (R i Hi)) L). Qed.

(* what the rest of a lid's update writes: the script cursor, the surface
   loader's counters and lists, the room counters *)
Definition upd_ids : list ident := [behavior_script._gCurBhvCommand; surface_load._gDynamicSurfacePartition; surface_load._gSurfaceNodesAllocated;
  surface_load._gSurfacesAllocated; object_helpers._gNumRoomedObjectsInMarioRoom; object_helpers._gNumRoomedObjectsNotInMarioRoom;
  (* a coin formation's respawn bits (LinkBox.resp_tgt) *)
  area._gPlayerSpawnInfos; wmotr_level_data._wmotr_seg7_macro_objs].
(* what a spawning native writes besides (LinkWalk.skipl): the random state,
   the mist table, find_floor's counters, the red-coin count *)
Definition spw_ids : list ident := [behavior_script._gRandomSeed16; behavior_actions._sMistParticles; obj_behaviors._gRedCoinsCollected; obj_behaviors._sObjFloor; behavior_actions._gMarioShotFromCannon;
  surface_collision._gFindFloorIncludeSurfaceIntangible; surface_collision._gNumFindFloorMisses; surface_collision._gNumCalls].
(* the globals the lid's update may write *)
Definition NBL : list ident := [OLP._gObjectPool; OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode]
  ++ (UnloadObj.ws_u ++ spw_ids) ++ SndXc.ps_globals ++ upd_ids.
(* off them; and in the pool every slot but the lid k0 and the new slot k,
   and of the lid the offsets own *)
Definition OFF (own : Z -> Prop) (k0 k : Z) : reg := fun b z =>
  (b = pool /\ exists j d, 0 <= j < NSLOT /\ (16 <= d < 96 \/ 104 <= d < 608) /\ z = j * OSZ + d /\ j <> k /\ (j <> k0 \/ own d))
  \/ (~ LsContract.gblk G NBL b /\ ~ PBW PB no so b z).
(* the one byte of the camera that H reads (rd_cut: cutscene, +48) is off
   what a walk writes; cam_ok_w gives it from the frame world *)
Definition cam_ok (m : mem) : Prop := forall b o, gl G m Mint32 camera._gCamera 0 = Some (Vptr b o) ->
  (forall id, Genv.find_symbol G id <> Some b) /\ ~ PBW PB no so b (Ptrofs.unsigned o + C_CUT).
Theorem cam_ok_w : forall m bnp bsp, FfWorld.cam_w G m ->
  Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Genv.find_symbol G surface_load._sSurfacePool = Some bsp ->
  Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> Mem.load Mint32 m bsp 0 = Some (Vptr PB so) -> cam_ok m.
Proof.
  intros m bnp bsp W Snp Ssp Ln Ls b o Lg. unfold gl in Lg. destruct (Genv.find_symbol G camera._gCamera) as [bg|] eqn:Sg; [ | discriminate Lg ].
  rewrite CM.load_eq in Lg.
  destruct (proj1 (FfWorld.cam_w_pins G m W) bg Sg b o Lg) as (ga & bad & o1 & Sa & La & Lc).
  destruct (FfWorld.cam_w_cb G m W ga bad o1 Sa La) as (cb & co & Lc' & Pg & _ & _ & _ & Pl). rewrite Lc in Lc'. injection Lc' as <- <-.
  destruct (FfWorld.cam_w_si G m W ga bad o1 Sa La) as (cb & co & Lc' & Si). rewrite Lc in Lc'. injection Lc' as <- <-.
  split.
  - intros id S. exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Pg)).
  - intros (E & R). subst b.
    pose proof (Pl _ _ bsp PB so (or_introl eq_refl) Ssp Ls) as P1. pose proof (Pl _ _ bnp PB no (or_intror (or_introl eq_refl)) Snp Ln) as P2.
    pose proof (Si bnp PB no Snp Ln) as P3. unfold FfWorld.CAM_SZ, FfWorld.SI_SPAN in *. unfold SI_SPAN in R. change C_CUT with 48 in R.
    destruct P1 as [P1 | P1]; [ exact (P1 eq_refl) | ]. destruct P2 as [P2 | P2]; [ exact (P2 eq_refl) | ]. destruct P3 as [P3 | P3]; [ exact (P3 eq_refl) | ]. lia.
Qed.
Lemma off_gl : forall own k0 k id b z, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) NBL = false -> OFF own k0 k b z.
Proof. intros own k0 k id b z S N. right. exact (conj (UnloadObj.gblk_not G NBL id b S N) (fun K => Gl id b S (proj1 K))). Qed.
Lemma off_pool : forall own k0 k j d n i, 0 <= j < NSLOT -> 104 <= d -> d + n <= 608 -> j <> k ->
  (j <> k0 \/ forall x, d <= x < d + n -> own x) -> j * OSZ + d <= i < j * OSZ + d + n -> OFF own k0 k pool i.
Proof.
  intros own k0 k j d n i Hj D1 D2 N O Hi. left. split; [ reflexivity | ]. exists j, (i - j * OSZ).
  split; [ exact Hj | split; [ lia | split; [ lia | split; [ exact N | ] ] ] ].
  destruct O as [O | O]; [ left; exact O | right; apply O; lia ].
Qed.
Lemma off_neg : forall own k0 k b z, OFF own k0 k b z -> b <> pool -> ~ LsContract.gblk G NBL b.
Proof. intros own k0 k b z [(E & _) | (N & _)] H; [ contradiction | exact N ]. Qed.
Lemma in_nbl : forall id b, In id NBL -> Genv.find_symbol G id = Some b -> LsContract.gblk G NBL b.
Proof. intros id b I S. exists id. split; assumption. Qed.

Lemma gl_kp : forall own k0 k m m' ch id z x, kp (OFF own k0 k) m m' -> existsb (Pos.eqb id) NBL = false ->
  gl G m ch id z = Some x -> gl G m' ch id z = Some x.
Proof.
  intros own k0 k m m' ch id z x K N H. unfold gl in *. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | discriminate H ].
  rewrite CM.load_eq in *. apply (K ch b z x); [ | exact H ]. intros i _. exact (off_gl own k0 k id b i S N).
Qed.
Lemma pl_kp : forall own k0 k m m' ch j d x, kp (OFF own k0 k) m m' -> 0 <= j < NSLOT -> 104 <= d -> d + size_chunk ch <= 608 ->
  j <> k -> (j <> k0 \/ forall y, d <= y < d + size_chunk ch -> own y) ->
  CM.load ch m pool (j * OSZ + d) = Some x -> CM.load ch m' pool (j * OSZ + d) = Some x.
Proof.
  intros own k0 k m m' ch j d x K Hj D1 D2 N O H. rewrite CM.load_eq in *. apply (K ch pool _ x); [ | exact H ].
  intros i Hi. exact (off_pool own k0 k j d _ i Hj D1 D2 N O Hi).
Qed.

  Tactic Notation "one" hyp(P) hyp(H) constr(f) constr(ch) constr(O) := match type of H with
    | match ?A with Some _ => _ | None => None end = Some _ =>
      let E := fresh "E" in destruct A eqn:E; [ | discriminate H ];
      rewrite (opt_keep f _ _ _ eq_refl (fun x => P ch O x ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) E) end.
  Tactic Notation "glo" hyp(GK) hyp(H) constr(f) constr(ch) constr(id) constr(z) := match type of H with
    | match ?A with Some _ => _ | None => None end = Some _ =>
      let E := fresh "E" in destruct A eqn:E; [ | discriminate H ];
      rewrite (opt_keep f _ _ _ eq_refl (fun x => GK ch id z x ltac:(vm_compute; reflexivity)) E) end.
  Tactic Notation "slo" hyp(K) hyp(km) hyp(H) constr(f) constr(ch) constr(d) hyp(Rkm) hyp(Nkm) hyp(Nkm0) := match type of H with
    | match ?A with Some _ => _ | None => None end = Some _ =>
      let E := fresh "E" in destruct A eqn:E; [ | discriminate H ];
      rewrite (opt_keep f _ _ _ eq_refl (fun x => pl_kp _ _ _ _ _ ch km d x K Rkm ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) Nkm (or_introl Nkm0)) E) end.
Lemma rd_lid_kp : forall own k0 k m m' j l, kp (OFF own k0 k) m m' -> 0 <= j < NSLOT -> j <> k0 -> j <> k ->
  rd_lid m pool j = Some l -> rd_lid m' pool j = Some l.
Proof.
  intros own k0 k m m' j l K Hj N0 N H.
  assert (P : forall ch d x, 104 <= d -> d + size_chunk ch <= 608 -> CM.load ch m pool (j * OSZ + d) = Some x -> CM.load ch m' pool (j * OSZ + d) = Some x)
    by (intros ch d x D1 D2; exact (pl_kp own k0 k m m' ch j d x K Hj D1 D2 N (or_introl N0))).
  unfold rd_lid, ld32 in *. cbv zeta in *.
  destruct (CM.load Mint32 m pool (j * OSZ + O_CMD)) as [[]|] eqn:E1; try discriminate H.
  rewrite (P Mint32 O_CMD _ ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) E1).
  destruct (zs (CM.load Mint16signed m pool (j * OSZ + O_FLAGS))) as [g|] eqn:E2; [ | discriminate H ].
  rewrite (opt_keep zs _ _ _ eq_refl (fun x => P Mint16signed O_FLAGS x ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) E2).
  destruct (zs (CM.load Mint32 m pool (j * OSZ + O_ACTION))) as [a|] eqn:E3; [ | discriminate H ].
  rewrite (opt_keep zs _ _ _ eq_refl (fun x => P Mint32 O_ACTION x ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) E3).
  destruct (zs (CM.load Mint32 m pool (j * OSZ + O_PREVACT))) as [p|] eqn:E4; [ | discriminate H ].
  rewrite (opt_keep zs _ _ _ eq_refl (fun x => P Mint32 O_PREVACT x ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) E4).
  destruct (zs (CM.load Mint32 m pool (j * OSZ + O_TIMER))) as [t|] eqn:E5; [ | discriminate H ].
  rewrite (opt_keep zs _ _ _ eq_refl (fun x => P Mint32 O_TIMER x ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) E5).
  exact H.
Qed.
Lemma rd_bud_kp : forall own k0 k m m' j l, kp (OFF own k0 k) m m' -> 0 <= j < NSLOT -> j <> k0 -> j <> k ->
  rd_bud m pool j = Some l -> rd_bud m' pool j = Some l.
Proof.
  intros own k0 k m m' j l K Hj N0 N H.
  assert (P : forall ch d x, 104 <= d -> d + size_chunk ch <= 608 -> CM.load ch m pool (j * OSZ + d) = Some x -> CM.load ch m' pool (j * OSZ + d) = Some x)
    by (intros ch d x D1 D2; exact (pl_kp own k0 k m m' ch j d x K Hj D1 D2 N (or_introl N0))).
  unfold rd_bud in *. cbv zeta in *.
  one P H zs Mint32 O_ACTION. one P H zs Mint32 O_BSTAT. one P H zu Mint32 O_INTST. one P H zs Mint32 O_BROLE.
  one P H fs Mfloat32 O_POSX. one P H fs Mfloat32 O_POSZ. one P H fs Mfloat32 O_FVEL. one P H fs Mfloat32 O_HRAD.
  exact H.
Qed.
Lemma rd_lid_k : forall m k l, rd_lid m pool k = Some l -> l_k l = k.
Proof.
  intros m k l H. unfold rd_lid in H. cbv zeta in H. destruct (ld32 _ _ _) as [[]|]; try discriminate H.
  repeat match type of H with match ?A with Some _ => _ | None => None end = _ => destruct A; [ | discriminate H ] end.
  injection H as <-. reflexivity.
Qed.

(* ---- 3. the lists ---- *)
(* what the step needs to know of the entry: from ow_core (rings, scripts,
   Mario's slot) and the camera (cam_ok) *)
Record vst (m : mem) (rs : list (list Z)) (k0 : Z) : Prop := {
  vs_rings : rings m pool la = Some rs;
  vs_nd : NoDup (concat rs);
  vs_in : In k0 (nth 9 rs []);
  vs_lid : runs G pool m k0 LIDS = true;
  vs_cmd : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) ->
    exists b o, Mem.load Mint32 m pool (j * OSZ + O_CMD) = Some (Vptr b o);
  vs_mar : exists km, In km (nth 0 rs []) /\ Mem.load Mint32 m gmo 0 = Some (slot_v pool km);
  vs_cam : cam_ok m }.

Lemma ring_rng : forall m rs i j, rings m pool la = Some rs -> (i < NLIST)%nat -> In j (nth i rs []) -> 0 <= j < NSLOT.
Proof. intros m rs i j R Hi I. exact (proj1 (proj2 (ObjLoop.ring_i_spec _ _ _ _ _ (ObjLoop.rings_nth _ _ _ _ R i Hi)) j I)). Qed.

Lemma runs_kp : forall own k0 k m m' j id, kp (OFF own k0 k) m m' -> 0 <= j < NSLOT -> j <> k -> (j <> k0 \/ forall y, 460 <= y < 464 -> own y) ->
  (exists b o, Mem.load Mint32 m pool (j * OSZ + O_CMD) = Some (Vptr b o)) -> runs G pool m' j id = runs G pool m j id.
Proof.
  intros own k0 k m m' j id K Hj N O (b & o & L). unfold runs, ld32. rewrite <- CM.load_eq in L.
  rewrite L, (pl_kp own k0 k m m' Mint32 j O_CMD _ K Hj ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) N O L).
  reflexivity.
Qed.

Lemma lids_put : forall m m' own k0 k l' lk ls, kp (OFF own k0 k) m m' -> (forall j, In j lk -> 0 <= j < NSLOT /\ j <> k) ->
  rd_lid m' pool k0 = Some l' ->
  all_some (map (rd_lid m pool) lk) = Some ls ->
  all_some (map (rd_lid m' pool) lk) = Some (map (fun x => if l_k x =? l_k l' then l' else x) ls).
Proof.
  intros m m' own k0 k l' lk ls K R L'. revert ls. pose proof (rd_lid_k _ _ _ L') as Ek.
  induction lk as [| j lk IH]; intros ls H; cbn [map all_some] in *; [ injection H as <-; reflexivity | ].
  destruct (rd_lid m pool j) as [lj|] eqn:Ej; [ | discriminate H ].
  destruct (all_some (map (rd_lid m pool) lk)) as [r|] eqn:Er; [ | discriminate H ]. injection H as <-.
  rewrite (IH (fun x Hx => R x (or_intror Hx)) r eq_refl). cbn [map]. rewrite (rd_lid_k _ _ _ Ej), Ek.
  destruct (R j (or_introl eq_refl)) as (Rj & Nj). destruct (Z.eqb_spec j k0) as [-> | N0].
  - rewrite L'. reflexivity.
  - rewrite (rd_lid_kp own k0 k m m' j lj K Rj N0 Nj Ej). reflexivity.
Qed.
Lemma buds_keep : forall m m' own k0 k lk ls, kp (OFF own k0 k) m m' -> (forall j, In j lk -> 0 <= j < NSLOT /\ j <> k0 /\ j <> k) ->
  all_some (map (rd_bud m pool) lk) = Some ls -> all_some (map (rd_bud m' pool) lk) = Some ls.
Proof.
  intros m m' own k0 k lk ls K R. revert ls. induction lk as [| j lk IH]; intros ls H; cbn [map all_some] in *; [ exact H | ].
  destruct (rd_bud m pool j) as [lj|] eqn:Ej; [ | discriminate H ].
  destruct (all_some (map (rd_bud m pool) lk)) as [r|] eqn:Er; [ | discriminate H ].
  destruct (R j (or_introl eq_refl)) as (Rj & N0 & Nj).
  rewrite (IH (fun x Hx => R x (or_intror Hx)) r eq_refl), (rd_bud_kp own k0 k m m' j lj K Rj N0 Nj Ej). exact H.
Qed.

(* THE VIEW AFTER A STEP: the lid's own cells are read again (rd_lid, runs) *)
Theorem view_put_g : forall own k0 k m m' rs v l', vst m rs k0 -> kp (OFF own k0 k) m m' ->
  runs G pool m' k0 LIDS = true ->
  (forall i, (i = 0 \/ i = 4 \/ i = 9)%nat -> ~ In k (nth i rs [])) ->
  ring_i m' pool la 9 = Some (nth 9 rs []) -> ring_i m' pool la 4 = Some (nth 4 rs []) ->
  rd_lid m' pool k0 = Some l' -> rd_view G m = Some v -> rd_view G m' = Some (put v l').
Proof.
  intros own k0 k m m' rs v l' [Vr Vn Vi Vl Vc (km & Mi & Ml) Vcam] K O Nk R9 R4 L' H.
  pose proof (ring_rng m rs 9 k0 Vr ltac:(unfold NLIST; lia) Vi) as Rk0.
  assert (GK : forall ch id z x, existsb (Pos.eqb id) NBL = false -> gl G m ch id z = Some x -> gl G m' ch id z = Some x)
    by (intros ch id z x; exact (gl_kp own k0 k m m' ch id z x K)).
  pose proof (ring_rng m rs 0 km Vr ltac:(unfold NLIST; lia) Mi) as Rkm.
  assert (Nkm0 : km <> k0) by (intros ->; exact (nodup_concat_disj rs 0 9 k0 Vn ltac:(discriminate) Mi Vi)).
  assert (Nkm : km <> k) by (intros ->; exact (Nk 0%nat (or_introl eq_refl) Mi)).
  unfold rd_view in H |- *. rewrite Hp, Hl in H |- *.
  destruct (rd_unl G m) as [u|] eqn:Eu; [ | discriminate H ].
  assert (Eu' : rd_unl G m' = Some u).
  { unfold rd_unl in Eu |- *. glo GK Eu zs Mint16signed save_file._gCurrSaveFileNum 0. glo GK Eu zs Mint16signed save_file._gCurrCourseNum 0.
    glo GK Eu zu Mint8unsigned save_file._gSaveBuffer (S_FILE * (z - 1) + S_STARS + z0). exact Eu. }
  rewrite Eu'.
  glo GK H zu Mint32 level_update._gMarioStates M_ACT. glo GK H zu Mint16unsigned level_update._gMarioStates M_ST.
  glo GK H fs Mfloat32 level_update._gMarioStates M_PX. glo GK H fs Mfloat32 level_update._gMarioStates M_PZ.
  assert (GM : gl G m Mint32 OLP._gMarioObject 0 = Some (slot_v pool km)) by (unfold gl; rewrite Hmo, CM.load_eq; exact Ml).
  rewrite (GK Mint32 OLP._gMarioObject 0 _ ltac:(vm_compute; reflexivity) GM). rewrite GM in H. unfold slot_v in H |- *.
  rewrite Ptrofs.unsigned_repr in H |- * by (change Ptrofs.max_unsigned with 4294967295; unfold NSLOT, OSZ in *; lia).
  slo K km H fs Mfloat32 O_POSX Rkm Nkm Nkm0. slo K km H fs Mfloat32 O_POSZ Rkm Nkm Nkm0.
  glo GK H zu Mint32 OLP._gTimeStopState 0.
  destruct (rd_cut G m) as [cut|] eqn:Ec; [ | discriminate H ].
  assert (Ec' : rd_cut G m' = Some cut).
  { unfold rd_cut in Ec |- *. destruct (gl G m Mint32 CA._gCamera 0) as [w|] eqn:Eg; [ | discriminate Ec ].
    rewrite (GK Mint32 CA._gCamera 0 _ ltac:(vm_compute; reflexivity) Eg). destruct w as [| | | | | b o]; try exact Ec.
    refine (opt_keep zu _ _ _ eq_refl _ Ec). intros x. rewrite !CM.load_eq. apply K. cbn [size_chunk]. intros i Hi. right. replace i with (Ptrofs.unsigned o + C_CUT) by lia. destruct (Vcam b o Eg) as (N1 & N2). split; [ intros (g & _ & Sg); exact (N1 g Sg) | exact N2 ]. }
  rewrite Ec'.
  glo GK H zs Mint16signed CA._gCutsceneTimer 0. glo GK H zs Mint16signed CA._sCutsceneShot 0.
  glo GK H zu Mint8unsigned CA._sObjectCutscene 0. glo GK H zu Mint8unsigned CA._gRecentCutscene 0.
  unfold ring_runs in H |- *.
  rewrite (ObjLoop.rings_nth _ _ _ _ Vr 9 ltac:(unfold NLIST; lia)), (ObjLoop.rings_nth _ _ _ _ Vr 4 ltac:(unfold NLIST; lia)) in H.
  rewrite R9, R4.
  assert (F9 : filter (fun j => runs G pool m' j LIDS) (nth 9 rs []) = filter (fun j => runs G pool m j LIDS) (nth 9 rs [])).
  { apply filter_ext_in. intros j Ij. destruct (Z.eq_dec j k0) as [-> | Nj]; [ congruence | ].
    apply (runs_kp own k0 k m m'); [ exact K | exact (ring_rng m rs 9 j Vr ltac:(unfold NLIST; lia) Ij) | | left; exact Nj | exact (Vc j (or_introl Ij)) ].
    intros ->. exact (Nk 9%nat ltac:(auto) Ij). }
  assert (F4 : filter (fun j => runs G pool m' j BUDS) (nth 4 rs []) = filter (fun j => runs G pool m j BUDS) (nth 4 rs [])).
  { apply filter_ext_in. intros j Ij. apply (runs_kp own k0 k m m'); [ exact K | exact (ring_rng m rs 4 j Vr ltac:(unfold NLIST; lia) Ij) | | left; intros ->; exact (nodup_concat_disj rs 4 9 k0 Vn ltac:(discriminate) Ij Vi) | exact (Vc j (or_intror Ij)) ].
    intros ->. exact (Nk 4%nat ltac:(auto) Ij). }
  rewrite F9, F4.
  destruct (all_some (map (rd_lid m pool) _)) as [ls|] eqn:El; [ | discriminate H ].
  destruct (all_some (map (rd_bud m pool) _)) as [bs|] eqn:Eb; [ | discriminate H ]. injection H as <-.
  assert (A9 : forall j, In j (filter (fun j => runs G pool m j LIDS) (nth 9 rs [])) -> 0 <= j < NSLOT /\ j <> k).
  { intros j Ij. apply filter_In in Ij as (Ij & _). split; [ exact (ring_rng m rs 9 j Vr ltac:(unfold NLIST; lia) Ij) | intros ->; exact (Nk 9%nat ltac:(auto) Ij) ]. }
  assert (A4 : forall j, In j (filter (fun j => runs G pool m j BUDS) (nth 4 rs [])) -> 0 <= j < NSLOT /\ j <> k0 /\ j <> k).
  { intros j Ij. apply filter_In in Ij as (Ij & _). split; [ exact (ring_rng m rs 4 j Vr ltac:(unfold NLIST; lia) Ij) | split ].
    - intros ->. exact (nodup_concat_disj rs 4 9 k0 Vn ltac:(discriminate) Ij Vi).
    - intros ->. exact (Nk 4%nat ltac:(auto) Ij). }
  rewrite (lids_put m m' own k0 k l' _ ls K A9 L' El), (buds_keep m m' own k0 k _ bs K A4 Eb). reflexivity.
Qed.

Corollary view_put : forall own k0 k m m' rs v l', vst m rs k0 -> kp (OFF own k0 k) m m' ->
  (forall y, 460 <= y < 464 -> own y) ->
  (forall i, (i = 0 \/ i = 4 \/ i = 9)%nat -> ~ In k (nth i rs [])) ->
  ring_i m' pool la 9 = Some (nth 9 rs []) -> ring_i m' pool la 4 = Some (nth 4 rs []) ->
  rd_lid m' pool k0 = Some l' -> rd_view G m = Some v -> rd_view G m' = Some (put v l').
Proof.
  intros own k0 k m m' rs v l' V K O Nk. apply (view_put_g own k0 k m m' rs v l' V K); [ | exact Nk ].
  rewrite (runs_kp own k0 k m m' k0 LIDS K (ring_rng m rs 9 k0 (vs_rings _ _ _ V) ltac:(unfold NLIST; lia) (vs_in _ _ _ V))
             ltac:(intros <-; exact (Nk 9%nat ltac:(auto) (vs_in _ _ _ V))) (or_intror O) (vs_cmd _ _ _ V k0 (or_introl (vs_in _ _ _ V)))).
  exact (vs_lid _ _ _ V).
Qed.

(* ---- 4. small facts of the view ---- *)
Lemma kp_mono : forall (P P' : reg) m m', (forall b z, P b z -> P' b z) -> kp P' m m' -> kp P m m'.
Proof. intros P P' m m' I K ch b z v R L. exact (K ch b z v (fun i Hi => I b i (R i Hi)) L). Qed.
Lemma off_mono : forall (own own' : Z -> Prop) k0 k b z, (forall d, own d -> own' d) -> OFF own k0 k b z -> OFF own' k0 k b z.
Proof.
  intros own own' k0 k b z I [(E & j & d & H1 & H2 & H3 & H4 & H5) | N]; [ left | right; exact N ].
  split; [ exact E | ]. exists j, d. repeat (split; [ assumption | ]). destruct H5 as [H5 | H5]; [ left; exact H5 | right; exact (I d H5) ].
Qed.
Lemma repr_s : forall i, Int.repr (Int.signed i) = i.
Proof. exact Int.repr_signed. Qed.

Lemma rd_lid_inv : forall m k l, rd_lid m pool k = Some l ->
  (exists b w, CM.load Mint32 m pool (k * OSZ + O_CMD) = Some (Vptr b w) /\ l_off l = Ptrofs.unsigned w)
  /\ (exists g, CM.load Mint16signed m pool (k * OSZ + O_FLAGS) = Some (Vint g) /\ l_flg l = Int.signed g)
  /\ CM.load Mint32 m pool (k * OSZ + O_ACTION) = Some (Vint (Int.repr (l_a l)))
  /\ CM.load Mint32 m pool (k * OSZ + O_PREVACT) = Some (Vint (Int.repr (l_p l)))
  /\ CM.load Mint32 m pool (k * OSZ + O_TIMER) = Some (Vint (Int.repr (l_t l)))
  /\ Int.min_signed <= l_t l <= Int.max_signed.
Proof.
  intros m k l H. unfold rd_lid, ld32 in H. cbv zeta in H.
  destruct (CM.load Mint32 m pool (k * OSZ + O_CMD)) as [[]|] eqn:E1; try discriminate H.
  assert (Z1 : forall a x, zs a = Some x -> exists i, a = Some (Vint i) /\ x = Int.signed i).
  { intros a x K. destruct a as [[]|]; try discriminate K. injection K as <-. eauto. }
  repeat match type of H with match zs ?A with Some _ => _ | None => None end = _ =>
    let E := fresh "E" in destruct (zs A) eqn:E; [ apply Z1 in E as (? & E & ->) | discriminate H ] end.
  injection H as <-. cbn [l_off l_flg l_a l_p l_t]. rewrite !Int.repr_signed.
  split; [ eauto | split; [ eauto | ] ]. repeat (split; [ assumption | ]). apply Int.signed_range.
Qed.
Lemma rd_lid_mk : forall m k b w g a p t, CM.load Mint32 m pool (k * OSZ + O_CMD) = Some (Vptr b w) ->
  CM.load Mint16signed m pool (k * OSZ + O_FLAGS) = Some (Vint g) ->
  CM.load Mint32 m pool (k * OSZ + O_ACTION) = Some (Vint (Int.repr a)) ->
  CM.load Mint32 m pool (k * OSZ + O_PREVACT) = Some (Vint (Int.repr p)) ->
  CM.load Mint32 m pool (k * OSZ + O_TIMER) = Some (Vint (Int.repr t)) ->
  Int.min_signed <= a <= Int.max_signed -> Int.min_signed <= p <= Int.max_signed -> Int.min_signed <= t <= Int.max_signed ->
  rd_lid m pool k = Some {| l_k := k; l_off := Ptrofs.unsigned w; l_flg := Int.signed g; l_a := a; l_p := p; l_t := t |}.
Proof.
  intros m k b w g a p t E1 E2 E3 E4 E5 Ha Hp' Ht. unfold rd_lid, ld32. cbv zeta. rewrite E1, E2, E3, E4, E5. cbn [zs].
  rewrite !Int.signed_repr by assumption. reflexivity.
Qed.

(* the save file's bit, along the step *)
Definition sav_ok (m : mem) : Prop :=
  (exists f, gl G m Mint16signed save_file._gCurrSaveFileNum 0 = Some (Vint f) /\ 1 <= Int.signed f <= 4)
  /\ (exists c, gl G m Mint16signed save_file._gCurrCourseNum 0 = Some (Vint c) /\ 0 <= Int.signed c <= 24).
Lemma rd_unl_kp : forall own k0 k m m' u, kp (OFF own k0 k) m m' -> rd_unl G m = Some u -> rd_unl G m' = Some u.
Proof.
  intros own k0 k m m' u K Eu.
  assert (GK : forall ch id z x, existsb (Pos.eqb id) NBL = false -> gl G m ch id z = Some x -> gl G m' ch id z = Some x)
    by (intros ch id z x; exact (gl_kp own k0 k m m' ch id z x K)).
  unfold rd_unl in Eu |- *. glo GK Eu zs Mint16signed save_file._gCurrSaveFileNum 0. glo GK Eu zs Mint16signed save_file._gCurrCourseNum 0.
  glo GK Eu zu Mint8unsigned save_file._gSaveBuffer (S_FILE * (z - 1) + S_STARS + z0). exact Eu.
Qed.
Lemma dm_unl : (prog_defmap save_file.prog) ! OB._save_file_is_cannon_unlocked = Some (Gfun (Internal save_file.f_save_file_is_cannon_unlocked)).
Proof. vm_compute. reflexivity. Qed.
Lemma unl_real : forall own k0 k m mm u, kp (OFF own k0 k) m mm -> sav_ok m -> rd_unl G m = Some u -> unl_ok G u mm.
Proof.
  intros own k0 k m mm u K ((f & Lf & Rf) & (c & Lc & Rc)) R v m' (b & fd & t & S & F & H).
  rewrite (is_fn_of lp _ _ _ (linked12_LO_save lp H12) dm_unl _ _ S F) in H.
  apply (gl_kp _ _ _ _ _ Mint16signed save_file._gCurrSaveFileNum 0 _ K ltac:(vm_compute; reflexivity)) in Lf.
  apply (gl_kp _ _ _ _ _ Mint16signed save_file._gCurrCourseNum 0 _ K ltac:(vm_compute; reflexivity)) in Lc.
  apply (unl_run G (cenv_of lp _ (linked12_LO_save lp H12)) _ _ _ _ _ H (rd_unl_kp _ _ _ _ _ _ K R)).
  - intros f' E. rewrite Lf in E. injection E as <-. exact Rf.
  - intros c' E. rewrite Lc in E. injection E as <-. exact Rc.
Qed.
Lemma view_unl : forall m v, rd_view G m = Some v -> rd_unl G m = Some (v_unl v).
Proof.
  intros m v H. unfold rd_view in H. rewrite Hp, Hl in H. destruct (rd_unl G m) as [u|]; [ | discriminate H ].
  do 4 (match type of H with match ?A with Some _ => _ | None => None end = _ => destruct A; [ | discriminate H ] end).
  destruct (gl G m Mint32 OLP._gMarioObject 0) as [[]|]; try discriminate H.
  repeat match type of H with match ?A with Some _ => _ | None => None end = _ => destruct A; [ | discriminate H ] end.
  injection H as <-. reflexivity.
Qed.

(* ---- 5. the native's frames ---- *)
Definition ownR (d : Z) : Prop := ~ (160 <= d < 168 \/ 172 <= d < 180 \/ 412 <= d < 416 \/ 332 <= d < 336).
Definition ownD (d : Z) : Prop := ~ (332 <= d < 336 \/ 116 <= d < 118).
Definition ownT (d : Z) : Prop := ~ (336 <= d < 344 \/ 396 <= d < 400).
Ltac owt := let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; cbv [size_chunk O_CMD O_FLAGS O_ACTION O_PREVACT O_TIMER RAW_OFF] in Hy; unfold ownR, ownD, ownT; lia.
Lemma ps_nbl : forall b, LsContract.gblk G SndXc.ps_globals b -> LsContract.gblk G NBL b.
Proof. intros b (g & I & S). exists g. split; [ unfold NBL; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact I | exact S ]. Qed.
Lemma ws_nbl : forall b, LsContract.gblk G UnloadObj.ws_u b -> LsContract.gblk G NBL b.
Proof. intros b (g & I & S). exists g. split; [ unfold NBL; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact I | exact S ]. Qed.
Lemma pool_ps : ~ LsContract.gblk G SndXc.ps_globals pool.
Proof. apply (UnloadObj.gblk_not G _ _ _ Hp). vm_compute. reflexivity. Qed.
Lemma pool_nbl : LsContract.gblk G NBL pool.
Proof. apply (in_nbl OLP._gObjectPool); [ left; reflexivity | exact Hp ]. Qed.

Notation RO k0 := (Ro pool (k0 * OSZ) (Qs lp)).
Lemma ro_kp : forall k0 m m', 0 <= k0 < NSLOT -> fr (RO k0) m m' -> kp (OFF ownR k0 (-1)) m m'.
Proof.
  intros k0 m m' R F. apply (kp_fr _ _ _ _ F). intros b z [(-> & j & d & Hj & Hd & -> & _ & H) | (N & _)] [K | K].
  - unfold Rl, rng in K. unfold ownR in H. destruct H as [H | H]; unfold OSZ in *; lia.
  - exact (pool_ps K).
  - unfold Rl, rng in K. apply N. destruct K as [(-> & _) | [(-> & _) | [(-> & _) | (-> & _)]]]; exact pool_nbl.
  - exact (N (ps_nbl b K)).
Qed.
Lemma rt_kp : forall k0 m m', 0 <= k0 < NSLOT -> fr (Rt pool (k0 * OSZ)) m m' -> kp (OFF ownT k0 (-1)) m m'.
Proof.
  intros k0 m m' R F. apply (kp_fr _ _ _ _ F). intros b z [(-> & j & d & Hj & Hd & -> & _ & H) | (N & _)] K.
  - unfold Rt, rng in K. unfold ownT in H. destruct H as [H | H]; unfold OSZ in *; lia.
  - unfold Rt, rng in K. apply N. destruct K as [(-> & _) | [(-> & _) | [(-> & _) | []]]]; exact pool_nbl.
Qed.
Lemma rd_kp : forall k0 k m m', 0 <= k0 < NSLOT -> 0 <= k < NSLOT -> fr (Rd pool (k0 * OSZ) (k * OSZ)) m m' -> kp (OFF ownD k0 k) m m'.
Proof.
  intros k0 k m m' R R' F. apply (kp_fr _ _ _ _ F). intros b z [(-> & j & d & Hj & Hd & -> & Hk & H) | (N & _)] K.
  - unfold Rd, rng in K. unfold ownD in H. destruct H as [H | H]; unfold OSZ in *; lia.
  - unfold Rd, rng in K. apply N. destruct K as [(-> & _) | [(-> & _) | [(-> & _) | (-> & _)]]]; exact pool_nbl.
Qed.
(* the rings, across a frame that misses the links *)
Lemma rings_fr : forall (F : reg) m m' rs k0, In k0 (nth 9 rs []) -> fr F m m' ->
  (forall j i, 0 <= j < NSLOT -> j * OSZ + 96 <= i < j * OSZ + 104 -> ~ F pool i) -> (forall i, ~ F la i) ->
  rings m pool la = Some rs -> rings m' pool la = Some rs.
Proof.
  intros F m m' rs k0 I0 (_ & U) H1 H2 R.
  destruct (ObjLoop.ring_i_spec _ _ _ _ _ (ObjLoop.rings_nth _ _ _ _ R 9 ltac:(unfold NLIST; lia))) as ((nx & L1 & _) & R9).
  destruct (R9 k0 I0) as (_ & nx2 & L2 & _). apply load_valid in L1, L2.
  refine (rings_keep pool la _ _ (fun i => conj L1 (H2 i)) _ _ _ (Npl lp pool la Hp Hl) U R).
  intros j i Hj Hi. split; [ exact L2 | apply (H1 j i Hj); unfold O_NEXT, O_PREV in Hi; lia ].
Qed.

(* ---- 6. the entry of a spawn ---- *)
Record est (m : mem) (rs : list (list Z)) (fs : list Z) : Prop := {
  es_free : free_list m pool fl = Some fs;
  es_nd : NoDup (concat rs ++ fs);
  es_gfx : gfx_ok G pool m;
  es_gol : Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero);
  es_scr : scr_ok G m;
  es_aud : fs = [] -> AudioInv.AudioInv G m;
  es_nb : Ple (Genv.genv_next G) (Mem.nextblock m) }.

Lemma took_k : forall m rs fs m1 rs1 k fs', NoDup (concat rs ++ fs) -> FullPool.took lp pool la fl bpg m rs fs m1 rs1 k fs' ->
  forall i, i <> 12%nat -> ~ In k (nth i rs []) /\ nth i rs1 [] = nth i rs [].
Proof.
  intros m rs fs m1 rs1 k fs' N [(-> & _ & ->) | (-> & _ & (l & t & r & E & -> & _))] i Hi.
  - split; [ | reflexivity ]. intros I. exact (nodup_app_disj _ _ k N (nth_in_concat rs i k I) (or_introl eq_refl)).
  - split; [ | exact (upd_nth_ne rs 12 i l [] Hi) ]. rewrite app_nil_r in N. intros I.
    apply (nodup_concat_disj rs i 12 k N Hi I). rewrite E. left. reflexivity.
Qed.

(* what the spawn leaves alone, as a frame *)
Definition SPR (k : Z) : reg := fun b z => AKEEP pool la fl bpg b z /\ KP pool (k * OSZ) b z /\ ~ LsContract.gblk G UnloadObj.ws_u b.
Lemma ls_nbl : forallb (fun g => negb (existsb (Pos.eqb g) NBL)) (OLP._gMarioObject :: LinkWalk.bset) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ls_nb : forall g b, g = OLP._gMarioObject \/ In g LinkWalk.bset -> Genv.find_symbol G g = Some b -> ~ LsContract.gblk G NBL b.
Proof.
  intros g b I S. apply (UnloadObj.gblk_not G NBL g b S). apply negb_true_iff.
  refine (proj1 (forallb_forall _ _) ls_nbl g _). destruct I as [-> | I]; [ left; reflexivity | right; exact I ].
Qed.
Lemma nbl_spr : forall k b z, ~ LsContract.gblk G NBL b -> SPR k b z.
Proof.
  intros k b' z N.
  assert (M1 : b' <> pool) by (intros ->; exact (N pool_nbl)).
  assert (M2 : b' <> la) by (intros ->; exact (N (in_nbl _ _ (or_intror (or_introl eq_refl)) Hl))).
  assert (M3 : b' <> fl) by (intros ->; exact (N (in_nbl _ _ (or_intror (or_intror (or_introl eq_refl))) Hf))).
  assert (M4 : b' <> bpg) by (intros ->; exact (N (in_nbl _ _ (or_intror (or_intror (or_intror (or_introl eq_refl)))) Hb))).
  split; [ split | split ].
  - intros [(K & _) | (K & _)]; [ exact (M1 K) | exact (M4 K) ].
  - intros [(K & _) | [K | K]]; [ exact (M1 K) | exact (M2 K) | exact (M3 K) ].
  - left. exact M1.
  - intros K. exact (N (ws_nbl b' K)).
Qed.
Lemma took_in : forall m rs fs m1 rs1 k fs', NoDup (concat rs ++ fs) -> List.length rs = NLIST -> FullPool.took lp pool la fl bpg m rs fs m1 rs1 k fs' ->
  forall i j, In j (nth i rs1 []) -> In j (nth i rs []) /\ j <> k.
Proof.
  intros m rs fs m1 rs1 k fs' N Len T i j Ij. destruct (Nat.eq_dec i 12) as [-> | Ni].
  2:{ destruct (took_k _ _ _ _ _ _ _ N T i Ni) as (N1 & N2). rewrite N2 in Ij. split; [ exact Ij | intros ->; exact (N1 Ij) ]. }
  destruct T as [(-> & _ & ->) | (-> & _ & (l & t & r & E & -> & _))].
  - split; [ exact Ij | intros -> ]. exact (nodup_app_disj _ _ k N (nth_in_concat rs 12 k Ij) (or_introl eq_refl)).
  - rewrite upd_nth_eq in Ij by (rewrite Len; unfold NLIST; lia). rewrite E. split; [ right; exact Ij | intros -> ].
    rewrite app_nil_r in N. assert (Lt : (12 < List.length rs)%nat) by (rewrite Len; unfold NLIST; lia).
    destruct (nth_split rs [] Lt) as (l1 & l2 & Er & _). rewrite E in Er. rewrite Er, concat_app in N. cbn [concat] in N.
    apply NoDup_app_remove_l in N. cbn [app] in N. inversion N as [| ? ? N1 _]. subst. apply N1. apply in_or_app. left. exact Ij.
Qed.
Lemma took_len : forall m rs fs m1 rs1 k fs', FullPool.took lp pool la fl bpg m rs fs m1 rs1 k fs' -> List.length rs1 = List.length rs.
Proof. intros m rs fs m1 rs1 k fs' [(_ & _ & ->) | (_ & _ & (l & t & r & _ & -> & _))]; [ reflexivity | apply upd_length ]. Qed.
Theorem spawn_un : forall m rs fs k0 v m1, est m rs fs -> rings m pool la = Some rs -> spawn G pool (k0 * OSZ) m v m1 ->
  exists k, v = slot_v pool k /\ 0 <= k < NSLOT /\ (forall i, (i = 0 \/ i = 4 \/ i = 9)%nat -> ~ In k (nth i rs []))
    /\ (exists rs', rings m1 pool la = Some rs' /\ nth 9 rs' [] = nth 9 rs [] /\ nth 4 rs' [] = nth 4 rs [])
    /\ Mem.unchanged_on (SPR k) m m1
    /\ (forall kr, k <> kr -> ListRel.LSR G kr m m1).
Proof.
  intros m rs fs k0 v m1 [E1 E2 E3 E4 E5 E6 E7] Vr (bc & Sbc & (b & fd & t & S & F & H)).
  rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_so _ _ S F) in H.
  destruct can_word as (Iv & w & Nw & Lw). destruct (E5 _ _ _ _ Sbc Iv Nw) as (vw & L & ->).
  change (4 * Z.of_nat 0) with (Ptrofs.unsigned Ptrofs.zero) in L.
  destruct (spawn_real lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ _ bc _ w _ _ _ Vr E1 E2 E3 E4 L
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (fun Z => conj (E6 Z) E7) H)
    as (mu & rs1 & k & fs' & T & Hk & -> & R & U & Lc').
  pose proof (took_k _ _ _ _ _ _ _ E2 T) as TK. pose proof R as R0. rewrite Lw in R. change (Z.to_nat 6) with 6%nat in R.
  assert (UQ : Mem.unchanged_on (SPR k) m m1).
  { apply (Mem.unchanged_on_trans _ m mu m1).
    + exact (FullPool.took_unch lp pool la fl bpg _ _ _ _ _ _ _ T).
    + apply (Mem.unchanged_on_implies _ _ _ _ U). intros b' z (A1 & A2 & _) _. exact (conj A1 A2). }
  exists k. split; [ reflexivity | split; [ exact Hk | split; [ | split; [ | split; [ exact UQ | ] ] ] ] ].
  - intros i Hi. exact (proj1 (TK i ltac:(lia))).
  - eexists. split; [ exact R | ]. rewrite !upd_nth_ne by discriminate. split; apply TK; discriminate.
  - intros kr Nk. pose proof (proj1 (proj1 (ObjRing.rings_iff pool m la rs (Npl lp pool la Hp Hl)) Vr)) as Len.
    refine (ListRel.lsr_spawn0 G kr pool la Hp Hl m m1 rs rs1 k OB._bhvCannon bc w Vr (took_in _ _ _ _ _ _ _ E2 Len T) (proj2 (TK 0%nat ltac:(lia))) (fun i N => proj2 (TK i N))
      _ Sbc L ltac:(rewrite Lw; lia) Nk (eq_trans (took_len _ _ _ _ _ _ _ T) Len) R0 Lc' _ _ _).
    + assert (Q : existsb (Pos.eqb OB._bhvCannon) LinkWalk.bset = true) by (vm_compute; reflexivity).
      apply existsb_exists in Q as (x & I & Q). apply Pos.eqb_eq in Q. subst x. exact I.
    + intros g b0 v0 I Sg L0. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ UQ); [ | exact L0 ]. intros i _. exact (nbl_spr k b0 i (ls_nb g b0 I Sg)).
    + intros j v0 Hj Njk L0. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ UQ); [ | exact L0 ]. intros i Hi. unfold O_CMD in Hi. cbn [size_chunk] in Hi.
      split; [ split | split ].
      * unfold Gkeep, GCELL, G_PREV, G_CHILD, OSZ in *. intros [(_ & j' & Hj' & K) | (K & _)]; [ lia | exact (Npb lp pool bpg Hp Hb K) ].
      * unfold RCELL, O_NEXT, O_PREV, OSZ in *. intros [(_ & j' & Hj' & K) | [K | K]]; [ lia | exact (Npl lp pool la Hp Hl K) | exact (Npf lp pool fl Hp Hf K) ].
      * unfold KP, OSZ in *. right. lia.
      * apply (UnloadObj.gblk_not G _ _ _ Hp). vm_compute. reflexivity.
    + intros j v0 Hj Njk _ _ L0. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ UQ); [ | exact L0 ]. intros i Hi. unfold O_FLAGS in Hi. cbn [size_chunk] in Hi.
      split; [ split | split ].
      * unfold Gkeep, GCELL, G_PREV, G_CHILD, OSZ in *. intros [(_ & j' & Hj' & K) | (K & _)]; [ lia | exact (Npb lp pool bpg Hp Hb K) ].
      * unfold RCELL, O_NEXT, O_PREV, OSZ in *. intros [(_ & j' & Hj' & K) | [K | K]]; [ lia | exact (Npl lp pool la Hp Hl K) | exact (Npf lp pool fl Hp Hf K) ].
      * unfold KP, OSZ in *. right. lia.
      * apply (UnloadObj.gblk_not G _ _ _ Hp). vm_compute. reflexivity.
Qed.
Lemma off_spr : forall k0 k b z, OFF (fun _ => True) k0 k b z -> SPR k b z.
Proof.
  intros k0 k.
  intros b' z [(-> & j & d & Hj & Hd & -> & Njk & _) | (N & _)].
  - split; [ split | split ].
    + unfold Gkeep, GCELL, G_PREV, G_CHILD, OSZ. intros [(_ & j' & Hj' & K) | (K & _)]; [ lia | exact (Npb lp pool bpg Hp Hb K) ].
    + unfold RCELL, O_NEXT, O_PREV, OSZ. intros [(_ & j' & Hj' & K) | [K | K]]; [ lia | exact (Npl lp pool la Hp Hl K) | exact (Npf lp pool fl Hp Hf K) ].
    + unfold KP, OSZ in *. right. lia.
    + apply (UnloadObj.gblk_not G _ _ _ Hp). vm_compute. reflexivity.
  - assert (M1 : b' <> pool) by (intros ->; exact (N pool_nbl)).
    assert (M2 : b' <> la) by (intros ->; exact (N (in_nbl _ _ (or_intror (or_introl eq_refl)) Hl))).
    assert (M3 : b' <> fl) by (intros ->; exact (N (in_nbl _ _ (or_intror (or_intror (or_introl eq_refl))) Hf))).
    assert (M4 : b' <> bpg) by (intros ->; exact (N (in_nbl _ _ (or_intror (or_intror (or_intror (or_introl eq_refl)))) Hb))).
    split; [ split | split ].
    + intros [(K & _) | (K & _)]; [ exact (M1 K) | exact (M4 K) ].
    + intros [(K & _) | [K | K]]; [ exact (M1 K) | exact (M2 K) | exact (M3 K) ].
    + left. exact M1.
    + intros K. exact (N (ws_nbl b' K)).
Qed.
Theorem spawn_step : forall m rs fs k0 v m1, est m rs fs -> rings m pool la = Some rs -> spawn G pool (k0 * OSZ) m v m1 ->
  exists k, v = slot_v pool k /\ 0 <= k < NSLOT /\ (forall i, (i = 0 \/ i = 4 \/ i = 9)%nat -> ~ In k (nth i rs []))
    /\ (exists rs', rings m1 pool la = Some rs' /\ nth 9 rs' [] = nth 9 rs [] /\ nth 4 rs' [] = nth 4 rs [])
    /\ kp (OFF (fun _ => True) k0 k) m m1.
Proof.
  intros m rs fs k0 v m1 E0 Vr S. destruct (spawn_un m rs fs k0 v m1 E0 Vr S) as (k & Ev & Hk & Nk & R & U & _).
  exists k. split; [ exact Ev | split; [ exact Hk | split; [ exact Nk | split; [ exact R | ] ] ] ].
  apply (kp_un _ _ _ _ U).
  exact (off_spr k0 k).
Qed.

(* ---- 7. the views ---- *)
Lemma slot_num : forall k, 0 <= k < NSLOT -> 0 <= k * OSZ /\ k * OSZ + 608 <= 4294967295.
Proof. intros k H. unfold NSLOT, OSZ in *. lia. Qed.
Lemma cur_kp : forall own k0 k m m' v, kp (OFF own k0 k) m m' -> Mem.load Mint32 m bco 0 = Some v -> Mem.load Mint32 m' bco 0 = Some v.
Proof. intros own k0 k m m' v K L. apply (K _ _ _ _ (fun i _ => off_gl own k0 k OB._gCurrentObject _ i Hco ltac:(vm_compute; reflexivity)) L). Qed.

(* what one native leaves of the lid: its action and flags; the rest as it was *)
Definition nat_lid (l l1 : lid) (r : option Z) : Prop :=
  l_k l1 = l_k l /\ l_off l1 = l_off l /\ l_p l1 = l_p l /\ l_t l1 = l_t l
  /\ match r with Some a' => live l1 = live l /\ l_a l1 = a' | None => live l1 = false /\ l_a l1 = 3 end.

Section NAT.
Variables (m : mem) (rs : list (list Z)) (fs : list Z) (k0 : Z) (v : view) (l : lid).
Hypothesis V : vst m rs k0.
Hypothesis E : est m rs fs.
Hypothesis Sv : sav_ok m.
Hypothesis Lc : Mem.load Mint32 m bco 0 = Some (slot_v pool k0).
Hypothesis Rv : rd_view G m = Some v.
Hypothesis Rl0 : rd_lid m pool k0 = Some l.

Lemma nk0 : 0 <= k0 < NSLOT.
Proof. exact (ring_rng m rs 9 k0 (vs_rings _ _ _ V) ltac:(unfold NLIST; lia) (vs_in _ _ _ V)). Qed.
Lemma lid_at0 : at_lid pool bco (k0 * OSZ) m (l_a l) (l_t l).
Proof.
  destruct (rd_lid_inv _ _ _ Rl0) as (_ & _ & A & _ & T & _). rewrite CM.load_eq in A, T.
  split; [ exact Lc | split; [ exact A | exact T ] ].
Qed.
Lemma lp_rng : Int.min_signed <= l_p l <= Int.max_signed.
Proof.
  pose proof Rl0 as R. unfold rd_lid in R. cbv zeta in R. destruct (ld32 _ _ _) as [[]|]; try discriminate R.
  destruct (zs (CM.load Mint16signed _ _ _)); [ | discriminate R ]. destruct (zs (CM.load Mint32 _ _ (_ + O_ACTION))); [ | discriminate R ].
  destruct (CM.load Mint32 _ _ (_ + O_PREVACT)) as [[]|]; try discriminate R. cbn [zs] in R.
  destruct (zs _); [ | discriminate R ]. injection R as <-. apply Int.signed_range.
Qed.
Lemma iv_sp : forall mx vx m1, mx = m -> Mem.load Mint32 mx bco 0 = Some (Vptr pool (Ptrofs.repr (k0 * OSZ))) ->
  spawn G pool (k0 * OSZ) mx vx m1 -> sp_ok pool bco (k0 * OSZ) vx m1.
Proof.
  intros mx vx m1 -> _ S. destruct (spawn_step m rs fs k0 vx m1 E (vs_rings _ _ _ V) S) as (k & -> & Hk & Nk & _ & K).
  assert (N : k <> k0) by (intros ->; exact (Nk 9%nat ltac:(auto) (vs_in _ _ _ V))).
  split; [ exact (cur_kp _ _ _ _ _ _ K Lc) | ]. exists (k * OSZ). pose proof (slot_num k Hk). pose proof nk0.
  split; [ reflexivity | ]. unfold NSLOT, OSZ in *. lia.
Qed.

Lemma reg_view : forall m1 a', fr (RO k0) m m1 -> at_lid pool bco (k0 * OSZ) m1 a' (l_t l) -> 0 <= a' <= 100 ->
  exists l1, rd_view G m1 = Some (put v l1) /\ rd_lid m1 pool k0 = Some l1 /\ nat_lid l l1 (Some a').
Proof.
  intros m1 a' F (_ & A & T) Ha. pose proof (ro_kp k0 m m1 nk0 F) as K. pose proof nk0 as Hk.
  destruct (rd_lid_inv _ _ _ Rl0) as ((b & w & C1 & C2) & (g & G1 & G2) & _ & P & _ & Bt).
  assert (PK : forall ch d x, 104 <= d -> d + size_chunk ch <= 608 -> (forall y, d <= y < d + size_chunk ch -> ownR y) ->
    CM.load ch m pool (k0 * OSZ + d) = Some x -> CM.load ch m1 pool (k0 * OSZ + d) = Some x)
    by (intros ch d x D1 D2 O; exact (pl_kp ownR k0 (-1) m m1 ch k0 d x K Hk D1 D2 ltac:(lia) (or_intror O))).
  apply PK in C1; [ | vm_compute; discriminate | vm_compute; discriminate | owt ].
  apply PK in G1; [ | vm_compute; discriminate | vm_compute; discriminate | owt ].
  apply PK in P; [ | vm_compute; discriminate | vm_compute; discriminate | owt ].
  rewrite <- CM.load_eq in A, T.
  pose proof (rd_lid_mk m1 k0 b w g a' (l_p l) (l_t l) C1 G1 A P T ltac:(num) lp_rng Bt) as L1.
  eexists. split; [ | split; [ exact L1 | ] ].
  - assert (R1 : rings m1 pool la = Some rs).
    { apply (rings_fr _ m m1 rs k0 (vs_in _ _ _ V) F); [ | | exact (vs_rings _ _ _ V) ].
      - intros j i Hj Hi [Q | Q]; [ unfold Rl, rng, OSZ in *; lia | exact (pool_ps Q) ].
      - intros i [Q | Q]; [ unfold Rl, rng in Q; pose proof (Npl lp pool la Hp Hl) as N; destruct Q as [(Q & _) | [(Q & _) | [(Q & _) | (Q & _)]]]; congruence | ].
        revert Q. apply (UnloadObj.gblk_not G _ _ _ Hl). vm_compute. reflexivity. }
    refine (view_put ownR k0 (-1) m m1 rs v _ V K ltac:(unfold ownR; lia) _ (ObjLoop.rings_nth _ _ _ _ R1 9 ltac:(unfold NLIST; lia))
              (ObjLoop.rings_nth _ _ _ _ R1 4 ltac:(unfold NLIST; lia)) L1 Rv).
    intros i Hi I. pose proof (ring_rng m rs i _ (vs_rings _ _ _ V) ltac:(unfold NLIST; lia) I). lia.
  - pose proof (rd_lid_k _ _ _ Rl0). unfold nat_lid, live. cbn [l_k l_off l_p l_t l_flg l_a]. rewrite <- C2, <- G2. auto 10.
Qed.

Lemma rem_view : forall m1, removed G pool bco (k0 * OSZ) m m1 ->
  exists l1, rd_view G m1 = Some (put v l1) /\ rd_lid m1 pool k0 = Some l1 /\ nat_lid l l1 None.
Proof.
  intros m1 (mu & co & S & (O1 & O2) & _ & F & _ & A & Fl). pose proof nk0 as Hk.
  destruct (spawn_step m rs fs k0 _ mu E (vs_rings _ _ _ V) S) as (k & Ek & Hk' & Nk & (rs' & R & R9 & R4) & K0).
  assert (Eco : co = k * OSZ).
  { unfold slot_v in Ek. pose proof (slot_num k Hk') as B. apply (f_equal (fun x => match x with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in Ek.
    rewrite !Ptrofs.unsigned_repr in Ek by num. exact Ek. }
  subst co. assert (Nk0 : k0 <> k) by (intros ->; exact (Nk 9%nat ltac:(auto) (vs_in _ _ _ V))).
  assert (K : kp (OFF ownD k0 k) m m1).
  { apply (kp_trans _ m mu m1); [ | exact (rd_kp k0 k mu m1 Hk Hk' F) ].
    apply (kp_mono _ _ _ _ (fun b z => off_mono ownD (fun _ => True) k0 k b z (fun _ _ => I)) K0). }
  destruct (rd_lid_inv _ _ _ Rl0) as ((b & w & C1 & C2) & _ & _ & P & T & Bt).
  assert (PK : forall ch d x, 104 <= d -> d + size_chunk ch <= 608 -> (forall y, d <= y < d + size_chunk ch -> ownD y) ->
    CM.load ch m pool (k0 * OSZ + d) = Some x -> CM.load ch m1 pool (k0 * OSZ + d) = Some x)
    by (intros ch d x D1 D2 O; exact (pl_kp ownD k0 k m m1 ch k0 d x K Hk D1 D2 Nk0 (or_intror O))).
  apply PK in C1; [ | vm_compute; discriminate | vm_compute; discriminate | owt ].
  apply PK in P; [ | vm_compute; discriminate | vm_compute; discriminate | owt ].
  apply PK in T; [ | vm_compute; discriminate | vm_compute; discriminate | owt ].
  rewrite <- CM.load_eq in A, Fl.
  pose proof (rd_lid_mk m1 k0 b w _ 3 (l_p l) (l_t l) C1 Fl A P T ltac:(num) lp_rng Bt) as L1.
  eexists. split; [ | split; [ exact L1 | ] ].
  - assert (R1 : rings m1 pool la = Some rs').
    { apply (rings_fr _ mu m1 rs' k0 ltac:(rewrite R9; exact (vs_in _ _ _ V)) F); [ | | exact R ].
      - intros j i Hj Hi Q. unfold Rd, rng, OSZ in *. lia.
      - intros i Q. unfold Rd, rng in Q. pose proof (Npl lp pool la Hp Hl) as N. destruct Q as [(Q & _) | [(Q & _) | [(Q & _) | (Q & _)]]]; congruence. }
    refine (view_put ownD k0 k m m1 rs v _ V K ltac:(unfold ownD; lia) Nk _ _ L1 Rv).
    + rewrite <- R9. exact (ObjLoop.rings_nth _ _ _ _ R1 9 ltac:(unfold NLIST; lia)).
    + rewrite <- R4. exact (ObjLoop.rings_nth _ _ _ _ R1 4 ltac:(unfold NLIST; lia)).
  - pose proof (rd_lid_k _ _ _ Rl0). unfold nat_lid, live. cbn [l_k l_off l_p l_t l_flg l_a]. rewrite <- C2. auto 10.
Qed.

Lemma q_off : forall b z, Qs lp b z -> b <> pool /\ b <> bco.
Proof.
  intros b z Q. split; intros ->; [ exact (pool_ps Q) | ].
  revert Q. apply (UnloadObj.gblk_not G _ _ _ Hco). vm_compute. reflexivity.
Qed.
Lemma unl_mm : forall mm, fr (RO k0) m mm -> unl_ok G (v_unl v) mm.
Proof. intros mm F. exact (unl_real _ _ _ _ _ _ (ro_kp k0 m mm nk0 F) Sv (view_unl m v Rv)). Qed.
Let Hcv := Hcs lp H12.
Let Hoo := slot_num k0 nk0.
Let Nco := Npc lp pool bco Hp Hco.

(* THE LOOP *)
Theorem loop_view : forall t0 m1 vr, (exists c, clk (l_a l) (l_a l) (l_t l) = Some c) \/ 3 <= l_a l <= 100 ->
  eval_funcall function_entry2 G m (Internal OB.f_bhv_cannon_closed_loop) [] t0 m1 vr ->
  exists l1, rd_view G m1 = Some (put v l1) /\ rd_lid m1 pool k0 = Some l1 /\ nat_lid l l1 (lid_next (v_unl v) (l_a l) (l_t l)).
Proof.
  intros t0 m1 vr C H.
  assert (Ha : 0 <= l_a l <= 100) by (destruct C as [(c & C) | C]; [ apply clk_cases in C; lia | lia ]).
  assert (C' : exists c, clk (l_a l) (l_a l) (l_t l) = Some c \/ 3 <= l_a l <= 100) by (destruct C as [(c & C) | C]; [ exists c; left; exact C | exists 0; right; exact C ]).
  destruct C' as (c & C').
  pose proof (loop_run G Hcv pool bco (k0 * OSZ) Hco Hoo Nco (v_unl v) (Qs lp) q_off
    (snd_real lp H12 pool bco Hco (k0 * OSZ) Hoo) (fun x => x = m) iv_sp
    (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_ini) (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_act)
    m t0 (l_a l) (l_t l) c m1 vr eq_refl lid_at0 C' unl_mm H) as R.
  unfold ran in R. destruct (lid_next (v_unl v) (l_a l) (l_t l)) as [a'|] eqn:N; [ | exact (rem_view m1 R) ].
  destruct R as (F & A). apply (reg_view m1 a' F A).
  unfold lid_next in N. destruct (l_a l =? 0); [ destruct (v_unl v); injection N as <-; lia | ].
  destruct (l_a l =? 1); [ destruct (l_t l =? 60); injection N as <-; lia | ].
  destruct (l_a l =? 2); [ destruct ((l_t l =? 80) && v_unl v); [ discriminate N | injection N as <-; lia ] | injection N as <-; lia ].
Qed.

(* THE INIT *)
Theorem init_view : forall t0 m1 vr,
  eval_funcall function_entry2 G m (Internal OB.f_bhv_cannon_closed_init) [] t0 m1 vr ->
  if v_unl v then exists l1, rd_view G m1 = Some (put v l1) /\ rd_lid m1 pool k0 = Some l1 /\ nat_lid l l1 None else m1 = m.
Proof.
  intros t0 m1 vr H.
  pose proof (init_run G Hcv pool bco (k0 * OSZ) Hco Hoo Nco (v_unl v) (fun x => x = m) iv_sp
    m t0 m1 vr eq_refl Lc (unl_mm m (fr_refl _ _)) H) as R.
  destruct (v_unl v); [ exact (rem_view m1 R) | exact R ].
Qed.
End NAT.

(* THE TIMER STEP *)
Theorem tail_view : forall m rs k0 v l, vst m rs k0 -> Mem.load Mint32 m bco 0 = Some (slot_v pool k0) ->
  rd_view G m = Some v -> rd_lid m pool k0 = Some l -> -32768 <= l_a l < 65536 -> -32768 <= l_p l < 65536 ->
  forall bf ty L, wp G (PTree.set behavior_script._filler (bf, ty) empty_env) (Ssequence ut1 ut2)
    (fun o _ m1 => o = Out_normal /\ exists l1, rd_view G m1 = Some (put v l1) /\ rd_lid m1 pool k0 = Some l1
       /\ l_k l1 = l_k l /\ l_off l1 = l_off l /\ live l1 = live l /\ (l_a l1, l_p l1, l_t l1) = tailc (l_a l) (l_p l) (l_t l)) L m.
Proof.
  intros m rs k0 v l V Lc Rv Rl0 Ba Bp bf ty L.
  pose proof (ring_rng m rs 9 k0 (vs_rings _ _ _ V) ltac:(unfold NLIST; lia) (vs_in _ _ _ V)) as Hk.
  destruct (rd_lid_inv _ _ _ Rl0) as ((b & w & C1 & C2) & (g & G1 & G2) & A & P & T & Bt).
  assert (At : at_lid pool bco (k0 * OSZ) m (l_a l) (l_t l)).
  { rewrite CM.load_eq in A, T. split; [ exact Lc | split; [ exact A | exact T ] ]. }
  rewrite CM.load_eq in P.
  apply (tail_run G (Hcs lp H12) pool bco (k0 * OSZ) Hco (slot_num k0 Hk) (Npc lp pool bco Hp Hco) m (l_a l) (l_p l) (l_t l) _ At Ba Bp ltac:(num) P).
  intros L1 m1. destruct (tailc (l_a l) (l_p l) (l_t l)) as ((a', p'), t') eqn:Et. intros F (_ & A1 & T1) P1. split; [ reflexivity | ].
  pose proof (rt_kp k0 m m1 Hk F) as K.
  assert (PK : forall ch d x, 104 <= d -> d + size_chunk ch <= 608 -> (forall y, d <= y < d + size_chunk ch -> ownT y) ->
    CM.load ch m pool (k0 * OSZ + d) = Some x -> CM.load ch m1 pool (k0 * OSZ + d) = Some x)
    by (intros ch d x D1 D2 O; exact (pl_kp ownT k0 (-1) m m1 ch k0 d x K Hk D1 D2 ltac:(lia) (or_intror O))).
  apply PK in C1; [ | vm_compute; discriminate | vm_compute; discriminate | owt ].
  apply PK in G1; [ | vm_compute; discriminate | vm_compute; discriminate | owt ].
  rewrite <- CM.load_eq in A1, T1, P1.
  assert (B : a' = l_a l /\ (p' = l_a l \/ p' = l_p l) /\ Int.min_signed <= t' <= Int.max_signed).
  { unfold tailc in Et. destruct (l_a l =? l_p l); injection Et as <- <- <-.
    - split; [ reflexivity | split; [ right; reflexivity | ] ]. destruct (l_t l <? 1073741823) eqn:Q; [ apply Z.ltb_lt in Q; num | exact Bt ].
    - split; [ reflexivity | split; [ left; reflexivity | num ] ]. }
  destruct B as (B1 & B2 & B3).
  pose proof (rd_lid_mk m1 k0 b w g a' p' t' C1 G1 A1 P1 T1 ltac:(num) ltac:(num) B3) as L2.
  eexists. split; [ | split; [ exact L2 | ] ].
  - assert (R1 : rings m1 pool la = Some rs).
    { apply (rings_fr _ m m1 rs k0 (vs_in _ _ _ V) F); [ | | exact (vs_rings _ _ _ V) ].
      - intros j i Hj Hi Q. unfold Rt, rng, OSZ in *. lia.
      - intros i Q. unfold Rt, rng in Q. pose proof (Npl lp pool la Hp Hl) as N. destruct Q as [(Q & _) | [(Q & _) | [(Q & _) | []]]]; congruence. }
    refine (view_put ownT k0 (-1) m m1 rs v _ V K ltac:(unfold ownT; lia) _ (ObjLoop.rings_nth _ _ _ _ R1 9 ltac:(unfold NLIST; lia))
              (ObjLoop.rings_nth _ _ _ _ R1 4 ltac:(unfold NLIST; lia)) L2 Rv).
    intros i Hi I. pose proof (ring_rng m rs i _ (vs_rings _ _ _ V) ltac:(unfold NLIST; lia) I). lia.
  - pose proof (rd_lid_k _ _ _ Rl0). unfold live. cbn [l_k l_off l_p l_t l_flg l_a]. rewrite <- C2, <- G2. auto 10.
Qed.

(* vst and est from the objects step's invariant *)
Lemma vst_ow : forall m sdp gdi bm rs fs k0, ow_core G pool la fl gol gmo sdp gdi bm m rs fs ->
  In k0 (nth 9 rs []) -> runs G pool m k0 LIDS = true ->
  cam_ok m -> vst m rs k0.
Proof.
  intros m sdp gdi bm rs fs k0 W I0 R C. destruct (ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (N & _).
  constructor; [ exact (ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) | exact (NoDup_app_remove_r _ _ N) | exact I0 | exact R | | | exact C ].
  - intros j Hj. destruct (ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j) as (id & b & o & _ & _ & L); [ destruct Hj as [Hj | Hj]; exact (nth_in_concat _ _ _ Hj) | ].
    exists b, o. exact L.
  - destruct (ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & L & _). exists km. split; assumption.
Qed.
Lemma est_ow : forall m sdp gdi bm rs fs, ow_core G pool la fl gol gmo sdp gdi bm m rs fs ->
  (fs = [] -> AudioInv.AudioInv G m) -> Ple (Genv.genv_next G) (Mem.nextblock m) -> est m rs fs.
Proof.
  intros m sdp gdi bm rs fs W A N. constructor; [ apply W | exact (proj1 (ow_part _ _ _ _ _ _ _ _ _ _ _ _ W)) | apply W | apply W | apply W | exact A | exact N ].
Qed.
End VIEW.
