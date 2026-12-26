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
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor area level_update camera.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require FullPool AudioInv RenderAnim SndXc UnloadObj LsContract ObjLoop.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfXf.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope opt_scope.

(* ---- 1. pure parts ---- *)
Lemma upd1_loop : forall u l l1 l2, l_off l <> 0 -> l_k l1 = l_k l -> l_k l2 = l_k l1 ->
  l_p l1 = l_p l -> l_t l1 = l_t l -> live l2 = live l1 -> (l_a l2, l_p l2, l_t l2) = tailc (l_a l1) (l_p l1) (l_t l1) ->
  match lid_next u (l_a l) (l_t l) with Some a' => live l1 = live l /\ l_a l1 = a' | None => live l1 = false /\ l_a l1 = 3 end ->
  upd1 u l l2.
Proof.
  intros u l l1 l2 O K1 K2 P T V E H. split; [ congruence | ].
  replace (l_off l =? 0) with false by (symmetry; apply Z.eqb_neq; exact O). cbn [andb].
  destruct (lid_next u (l_a l) (l_t l)) as [a'|]; destruct H as (H1 & H2).
  - split; [ congruence | ]. rewrite E, P, T, H2. reflexivity.
  - split; [ congruence | ]. rewrite H2 in E. unfold tailc in E. destruct (3 =? l_p l1); injection E as -> _ _; reflexivity.
Qed.
(* from the script's first word, unlocked: init removes the lid, the loop
   finds action 3 and does nothing *)
Lemma upd1_init : forall l l1 l2, l_off l = 0 -> l_k l1 = l_k l -> l_k l2 = l_k l1 -> live l1 = false -> l_a l1 = 3 ->
  live l2 = live l1 -> (l_a l2, l_p l2, l_t l2) = tailc (l_a l1) (l_p l1) (l_t l1) -> upd1 true l l2.
Proof.
  intros l l1 l2 O K1 K2 V A V2 E. split; [ congruence | ]. rewrite O. cbn [Z.eqb andb]. split; [ congruence | ].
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

(* ---- 2. the kept cells ---- *)
Definition kp (P : reg) (m m' : mem) : Prop := forall ch b z v,
  (forall i, z <= i < z + size_chunk ch -> P b i) -> Mem.load ch m b z = Some v -> Mem.load ch m' b z = Some v.
Lemma kp_trans : forall P m1 m2 m3, kp P m1 m2 -> kp P m2 m3 -> kp P m1 m3.
Proof. intros P m1 m2 m3 A B ch b z v R L. exact (B ch b z v R (A ch b z v R L)). Qed.
Lemma kp_fr : forall (P F : reg) m m', fr F m m' -> (forall b z, P b z -> ~ F b z) -> kp P m m'.
Proof. intros P F m m' H D ch b z v R L. exact (fr_keep F m m' ch b z v H L (fun i Hi => D b i (R i Hi))). Qed.
Lemma kp_un : forall (P Q : reg) m m', Mem.unchanged_on Q m m' -> (forall b z, P b z -> Q b z) -> kp P m m'.
Proof. intros P Q m m' U D ch b z v R L. exact (Mem.load_unchanged_on _ _ _ _ _ _ _ U (fun i Hi => D b i (R i Hi)) L). Qed.

(* the globals the lid's native may write *)
Definition NBL : list ident := [OLP._gObjectPool; OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode]
  ++ UnloadObj.ws_u ++ SndXc.ps_globals.
(* off them; and in the pool every slot but the lid k0 and the new slot k,
   and of the lid the offsets own *)
Definition OFF (own : Z -> Prop) (k0 k : Z) : reg := fun b z =>
  (b = pool /\ exists j d, 0 <= j < NSLOT /\ 104 <= d < 608 /\ z = j * OSZ + d /\ j <> k /\ (j <> k0 \/ own d))
  \/ ~ LsContract.gblk G NBL b.
Lemma off_gl : forall own k0 k id b z, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) NBL = false -> OFF own k0 k b z.
Proof. intros own k0 k id b z S N. right. exact (UnloadObj.gblk_not G NBL id b S N). Qed.
Lemma off_pool : forall own k0 k j d n i, 0 <= j < NSLOT -> 104 <= d -> d + n <= 608 -> j <> k ->
  (j <> k0 \/ forall x, d <= x < d + n -> own x) -> j * OSZ + d <= i < j * OSZ + d + n -> OFF own k0 k pool i.
Proof.
  intros own k0 k j d n i Hj D1 D2 N O Hi. left. split; [ reflexivity | ]. exists j, (i - j * OSZ).
  split; [ exact Hj | split; [ lia | split; [ lia | split; [ exact N | ] ] ] ].
  destruct O as [O | O]; [ left; exact O | right; apply O; lia ].
Qed.
Lemma off_neg : forall own k0 k b z, OFF own k0 k b z -> b <> pool -> ~ LsContract.gblk G NBL b.
Proof. intros own k0 k b z [(E & _) | N] H; [ contradiction | exact N ]. Qed.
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

Lemma rd_lid_kp : forall own k0 k m m' j l, kp (OFF own k0 k) m m' -> 0 <= j < NSLOT -> j <> k0 -> j <> k ->
  rd_lid m pool j = Some l -> rd_lid m' pool j = Some l.
Proof.
  intros own k0 k m m' j l K Hj N0 N H.
  assert (P : forall ch d x, 104 <= d -> d + size_chunk ch <= 608 -> CM.load ch m pool (j * OSZ + d) = Some x -> CM.load ch m' pool (j * OSZ + d) = Some x)
    by (intros ch d x D1 D2; exact (pl_kp own k0 k m m' ch j d x K Hj D1 D2 N (or_introl N0))).
  unfold rd_lid, ld32 in *. cbv zeta in *.
  destruct (CM.load Mint32 m pool (j * OSZ + O_CMD)) as [[]|] eqn:E1; try discriminate H.
  rewrite (P _ _ _ ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) E1).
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
  Ltac one P H f ch O := match type of H with
    | match ?A with Some _ => _ | None => None end = Some _ =>
      let E := fresh "E" in destruct A eqn:E; [ | discriminate H ];
      rewrite (opt_keep f _ _ _ eq_refl (fun x => P ch O x ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) E) end.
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
   Mario's slot) and the camera's pins (its block is no global's) *)
Record vst (m : mem) (rs : list (list Z)) (k0 : Z) : Prop := {
  vs_rings : rings m pool la = Some rs;
  vs_nd : NoDup (concat rs);
  vs_in : In k0 (nth 9 rs []);
  vs_lid : runs G pool m k0 LIDS = true;
  vs_cmd : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) ->
    exists b o, Mem.load Mint32 m pool (j * OSZ + O_CMD) = Some (Vptr b o);
  vs_mar : exists km, In km (nth 0 rs []) /\ Mem.load Mint32 m gmo 0 = Some (slot_v pool km);
  vs_cam : forall b o, gl G m Mint32 camera._gCamera 0 = Some (Vptr b o) -> ~ LsContract.gblk G NBL b }.

Lemma ring_rng : forall m rs i j, rings m pool la = Some rs -> (i < NLIST)%nat -> In j (nth i rs []) -> 0 <= j < NSLOT.
Proof. intros m rs i j R Hi I. exact (proj1 (proj2 (ObjLoop.ring_i_spec _ _ _ _ _ (ObjLoop.rings_nth _ _ _ _ R i Hi)) j I)). Qed.

Lemma runs_kp : forall own k0 k m m' j id, kp (OFF own k0 k) m m' -> 0 <= j < NSLOT -> j <> k -> (forall y, 460 <= y < 464 -> own y) ->
  (exists b o, Mem.load Mint32 m pool (j * OSZ + O_CMD) = Some (Vptr b o)) -> runs G pool m' j id = runs G pool m j id.
Proof.
  intros own k0 k m m' j id K Hj N O (b & o & L). unfold runs, ld32. rewrite <- CM.load_eq in L.
  rewrite L, (pl_kp own k0 k m m' Mint32 j O_CMD _ K Hj ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) N (or_intror O) L).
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

(* THE VIEW AFTER A STEP *)
Theorem view_put : forall own k0 k m m' rs v l', vst m rs k0 -> kp (OFF own k0 k) m m' ->
  (forall y, 460 <= y < 464 -> own y) ->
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
  Ltac glo GK H f ch id z := match type of H with
    | match ?A with Some _ => _ | None => None end = Some _ =>
      let E := fresh "E" in destruct A eqn:E; [ | discriminate H ];
      rewrite (opt_keep f _ _ _ eq_refl (fun x => GK ch id z x ltac:(vm_compute; reflexivity)) E) end.
  destruct (rd_unl G m) as [u|] eqn:Eu; [ | discriminate H ].
  assert (Eu' : rd_unl G m' = Some u).
  { unfold rd_unl in Eu |- *. glo GK Eu zs Mint16signed save_file._gCurrSaveFileNum 0. glo GK Eu zs Mint16signed save_file._gCurrCourseNum 0.
    glo GK Eu zu Mint8unsigned save_file._gSaveBuffer (S_FILE * (z - 1) + S_STARS + z0). exact Eu. }
  rewrite Eu'.
  glo GK H zu Mint32 level_update._gMarioStates M_ACT. glo GK H zu Mint16unsigned level_update._gMarioStates M_ST.
  glo GK H fs Mfloat32 level_update._gMarioStates M_PX. glo GK H fs Mfloat32 level_update._gMarioStates M_PZ.
  assert (GM : gl G m Mint32 OLP._gMarioObject 0 = Some (slot_v pool km)) by (unfold gl; rewrite Hmo, CM.load_eq; exact Ml).
  rewrite (GK _ _ _ _ ltac:(vm_compute; reflexivity) GM). rewrite GM in H. unfold slot_v in H |- *.
  rewrite Ptrofs.unsigned_repr in H |- * by (change Ptrofs.max_unsigned with 4294967295; unfold NSLOT, OSZ in *; lia).
  Ltac slo K km H f ch d Rkm Nkm Nkm0 := match type of H with
    | match ?A with Some _ => _ | None => None end = Some _ =>
      let E := fresh "E" in destruct A eqn:E; [ | discriminate H ];
      rewrite (opt_keep f _ _ _ eq_refl (fun x => pl_kp _ _ _ _ _ ch km d x K Rkm ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) Nkm (or_introl Nkm0)) E) end.
  slo K km H fs Mfloat32 O_POSX Rkm Nkm Nkm0. slo K km H fs Mfloat32 O_POSZ Rkm Nkm Nkm0.
  glo GK H zu Mint32 OLP._gTimeStopState 0.
  destruct (rd_cut G m) as [cut|] eqn:Ec; [ | discriminate H ].
  assert (Ec' : rd_cut G m' = Some cut).
  { unfold rd_cut in Ec |- *. destruct (gl G m Mint32 CA._gCamera 0) as [w|] eqn:Eg; [ | discriminate Ec ].
    rewrite (GK _ _ _ _ ltac:(vm_compute; reflexivity) Eg). destruct w as [| | | | | b o]; try exact Ec.
    refine (opt_keep zu _ _ _ eq_refl _ Ec). intros x. rewrite !CM.load_eq. apply K. intros i _. right. exact (Vcam b o Eg). }
  rewrite Ec'.
  glo GK H zs Mint16signed CA._gCutsceneTimer 0. glo GK H zs Mint16signed CA._sCutsceneShot 0.
  glo GK H zu Mint8unsigned CA._sObjectCutscene 0. glo GK H zu Mint8unsigned CA._gRecentCutscene 0.
  unfold ring_runs in H |- *.
  rewrite (ObjLoop.rings_nth _ _ _ _ Vr 9 ltac:(unfold NLIST; lia)), (ObjLoop.rings_nth _ _ _ _ Vr 4 ltac:(unfold NLIST; lia)) in H.
  rewrite R9, R4.
  assert (F9 : filter (fun j => runs G pool m' j LIDS) (nth 9 rs []) = filter (fun j => runs G pool m j LIDS) (nth 9 rs [])).
  { apply filter_ext_in. intros j Ij. apply (runs_kp own k0 k m m'); [ exact K | exact (ring_rng m rs 9 j Vr ltac:(unfold NLIST; lia) Ij) | | exact O | exact (Vc j (or_introl Ij)) ].
    intros ->. exact (Nk 9%nat ltac:(auto) Ij). }
  assert (F4 : filter (fun j => runs G pool m' j BUDS) (nth 4 rs []) = filter (fun j => runs G pool m j BUDS) (nth 4 rs [])).
  { apply filter_ext_in. intros j Ij. apply (runs_kp own k0 k m m'); [ exact K | exact (ring_rng m rs 4 j Vr ltac:(unfold NLIST; lia) Ij) | | exact O | exact (Vc j (or_intror Ij)) ].
    intros ->. exact (Nk 4%nat ltac:(auto) Ij). }
  rewrite F9, F4.
  destruct (all_some (map (rd_lid m pool) _)) as [ls|] eqn:El; [ | discriminate H ].
  destruct (all_some (map (rd_bud m pool) _)) as [bs|] eqn:Eb; [ | discriminate H ]. injection H as <-.
  rewrite (lids_put m m' own k0 k l' _ ls K) with (4 := El); [ | | exact L' ].
  2:{ intros j Ij. apply filter_In in Ij as (Ij & _). split; [ exact (ring_rng m rs 9 j Vr ltac:(unfold NLIST; lia) Ij) | intros ->; exact (Nk 9%nat ltac:(auto) Ij) ]. }
  rewrite (buds_keep m m' own k0 k _ bs K) with (2 := Eb); [ reflexivity | ].
  intros j Ij. apply filter_In in Ij as (Ij & _). split; [ exact (ring_rng m rs 4 j Vr ltac:(unfold NLIST; lia) Ij) | split ].
  - intros ->. exact (nodup_concat_disj rs 4 9 k0 Vn ltac:(discriminate) Ij Vi).
  - intros ->. exact (Nk 4%nat ltac:(auto) Ij).
Qed.
End VIEW.
