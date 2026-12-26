(* ======================================================================= *)
(* LidSurf.v -- the surface half of clause H across a real load of a lid's   *)
(* or a box's mesh (SurfLocm.lid_run / box_run give `grew`).                 *)
(*   grew_ds    a per-surface fact of the partitions' surfaces goes through  *)
(*              a load: old surfaces are untouched, each new one has its x   *)
(*              and z within 224 * c 3 + 1 of the object's                   *)
(*   lid_off    so a lid's off_box is kept (its x is home .. home + 200)     *)
(*   box_ds, lid_ds   and ds, for the seven boxes *)
(*              at their level x, z, and for both lids (angles 0: c 3 = 1,   *)
(*              so the lid beside the buddy keeps to z >= 5200 - 224)        *)
(*   quiet_sd   steps that store nowhere the loader looks keep all of it    *)
(* The transform's reach is 224 * c 3 (SurfVerts.ang_ok).                   *)
(*   grew_fat   the second half of ds (fat_at): a new surface that is a line  *)
(*              seen from above has a normal y of +-0 (SurfRead.flat0)       *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events.
From SM64.Generated Require surface_load.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import FloorList.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.SurfLists Unwired.SurfLeaves Unwired.SurfAdd Unwired.SurfXf Unwired.SurfRead Unwired.SurfObj.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module SL := surface_load.

Lemma nl_on : forall P no, Ptrofs.unsigned no + 56000 <= 4294967295 -> forall m v ns ss, nl P no m v ns ss -> forall s, In s ss -> on_list m v s.
Proof.
  intros P no Hn m v ns ss H. induction H as [| o ns s0 ss nx N A B C IH]; intros s I; [ destruct I | ].
  destruct (uadd no Hn o N) as (U1 & U2). destruct I as [<- | I].
  - apply ol_here. cbn [Mem.loadv]. rewrite U1. exact A.
  - apply ol_next with nx; [ cbn [Mem.loadv]; rewrite U2; exact B | exact (IH s I) ].
Qed.
Lemma on_nl : forall P no, Ptrofs.unsigned no + 56000 <= 4294967295 -> forall m v ns ss, nl P no m v ns ss -> forall s, on_list m v s -> In s ss.
Proof.
  intros P no Hn m v ns ss H s O. exact (OW.swalk_on_list P no m v s O _ _ (nl_sfuel P no Hn m v ns ss H)).
Qed.

Section G.
Variable ge : genv.
Variable P : block.
Variables no so : ptrofs.
Notation S0 := (Ptrofs.unsigned so).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp : block.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variable lo : Z.

Lemma s16_at : forall m i d x, 0 <= i < 2300 -> 0 <= d <= 44 -> SurfAdd.s16 x -> Mem.load Mint16signed m P (S0 + 48 * i + d) = Some (Vint (Int.repr x)) ->
  LidHold.s16 m P (Ptrofs.repr (S0 + 48 * i)) d = Some x.
Proof.
  intros m i d x Hi Hd Hx L. pose proof (lay no so LY) as Hl. unfold SurfAdd.s16 in Hx. unfold LidHold.s16. cbn [Mem.loadv].
  assert (E : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr d)) = S0 + 48 * i + d).
  { rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; try reflexivity; change Ptrofs.max_unsigned with 4294967295;
      rewrite ?Ptrofs.unsigned_repr; try (change Ptrofs.max_unsigned with 4294967295); lia. }
  rewrite E, L. unfold zs. rewrite Int.signed_repr; [ reflexivity | cbn; lia ].
Qed.

(* what a surface slot holds decides Pr: old surfaces keep it, new ones have sverts *)
Definition srf_at (i : Z) : val := Vptr P (Ptrofs.repr (S0 + 48 * i)).
Theorem grew_per : forall (Pr : mem -> val -> Prop) X m m' n n' a a' obj c,
  (forall z, ~ X P z) -> n' <= 7000 -> 0 <= a -> a' <= 2300 ->
  lst ge P no so bnp bsp bna bsa bdp lo m n a ->
  grew ge P no so bnp bsp bna bsa bdp lo X m m' n n' a a' obj c ->
  (forall i, 0 <= i < 2300 -> (forall ch d, 0 <= d -> d + size_chunk ch <= 48 ->
      Mem.loadv ch m' (Vptr P (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr d)))
      = Mem.loadv ch m (Vptr P (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr d)))) -> Pr m (srf_at i) -> Pr m' (srf_at i)) ->
  (forall i, a <= i < a' -> SurfRead.sverts P so m' i c -> Pr m' (srf_at i)) ->
  (forall s, on_part ge m s -> Pr m s) -> forall s, on_part ge m' s -> Pr m' s.
Proof.
  intros Pr X m m' n n' a a' obj c NX Hn Ha Ha' L Gr HK HN Old s (hd' & (id & bp & o & Hi & Hs & Lh) & OL).
  pose proof (lay no so LY) as Hl. destruct Gr as [Ga Gn Fr Pg _ _ Sv]. cbn [Mem.loadv] in Lh.
  destruct (Pg id bp _ hd' (conj Hi Hs) Lh) as (hd & ns & ss & ns' & ss' & Lh0 & K & K' & _ & I2 & _).
  destruct (I2 s (on_nl _ _ (lay0 no so LY) _ _ _ _ K' s OL)) as [I | (i & Hin & ->)].
  - (* an old surface *)
    destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L id bp _ hd (conj Hi Hs) Lh0) as (ns0 & ss0 & K0 & _ & J).
    destruct (nl_det _ _ _ _ _ _ K _ _ K0) as (-> & ->). destruct (J s I) as (i & Hin & ->).
    apply (HK i ltac:(lia)).
    { intros ch d D1 D2. pose proof (size_chunk_pos ch) as Sz. cbn [Mem.loadv].
      assert (E : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr d)) = S0 + 48 * i + d).
      { rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; try reflexivity; change Ptrofs.max_unsigned with 4294967295;
          rewrite ?Ptrofs.unsigned_repr; try (change Ptrofs.max_unsigned with 4294967295); lia. }
      rewrite E. apply (fr_load _ _ _ _ _ _ Fr (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ L)).
      intros y Hy [[(E1 & _) | [(E1 & _) | [(_ & Q1) | [(k & Hk & (_ & Q1)) | [(_ & Q1) | (E1 & _)]]]]] | I1].
      - exact (Gl _ _ Sna (eq_sym E1)).
      - exact (Gl _ _ Ssa (eq_sym E1)).
      - lia.
      - lia.
      - lia.
      - exact (Gl _ _ Sdp (eq_sym E1)).
      - exact (NX _ I1). }
    apply Old. exists hd. split; [ exists id, bp, o; exact (conj Hi (conj Hs Lh0)) | exact (nl_on _ _ (lay0 no so LY) _ _ _ _ K _ I) ].
  - (* a new one *)
    exact (HN i Hin (Sv i Hin)).
Qed.

(* the slot's cells unchanged, so are the facts *)
Definition same_slot (m m' : mem) (i : Z) : Prop := forall ch d, 0 <= d -> d + size_chunk ch <= 48 ->
  Mem.loadv ch m' (Vptr P (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr d)))
  = Mem.loadv ch m (Vptr P (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr d))).
Lemma slot_ds : forall (R : option val -> Prop) Q m m' i, same_slot m m' i ->
  (R (sobj m (srf_at i)) -> ds_at m Q (srf_at i)) -> R (sobj m' (srf_at i)) -> ds_at m' Q (srf_at i).
Proof.
  intros R Q m m' i KE D HR b o0 E NZ. unfold srf_at in *. injection E as <- <-. cbn [sobj] in HR, NZ, D. rewrite KE in HR, NZ by (cbn [size_chunk]; lia).
  destruct (D HR _ _ eq_refl NZ) as (x1 & z1 & x2 & z2 & x3 & z3 & D').
  exists x1, z1, x2, z2, x3, z3. unfold LidHold.s16 in *. rewrite !KE by (cbn [size_chunk]; lia). exact D'.
Qed.
Lemma slot_fat : forall m m' i, same_slot m m' i -> fat_at m (srf_at i) -> fat_at m' (srf_at i).
Proof.
  intros m m' i KE D b o0 E NZ. unfold srf_at in *. injection E as <- <-. cbn [sobj] in NZ, D. rewrite KE in NZ by (cbn [size_chunk]; lia).
  destruct (D _ _ eq_refl NZ) as (x1 & z1 & x2 & z2 & x3 & z3 & ny & D').
  exists x1, z1, x2, z2, x3, z3, ny. unfold LidHold.s16 in *. rewrite !KE by (cbn [size_chunk]; lia). exact D'.
Qed.

(* R: which objects' surfaces the fact is about; Q: the fact on x and z *)
Theorem grew_ds : forall (R : option val -> Prop) (Q : Z -> Z -> Z -> Z -> Z -> Z -> bool) X m m' n n' a a' obj c,
  (forall z, ~ X P z) -> n' <= 7000 -> 0 <= a -> a' <= 2300 -> -20000 <= c 0 <= 20000 -> -20000 <= c 2 <= 20000 -> 1 <= c 3 <= 2 ->
  lst ge P no so bnp bsp bna bsa bdp lo m n a ->
  grew ge P no so bnp bsp bna bsa bdp lo X m m' n n' a a' obj c ->
  (forall x1 z1 x2 z2 x3 z3, SurfRead.near c 0 x1 -> SurfRead.near c 0 x2 -> SurfRead.near c 0 x3 -> SurfRead.near c 2 z1 -> SurfRead.near c 2 z2 -> SurfRead.near c 2 z3 -> Q x1 z1 x2 z2 x3 z3 = true) ->
  (forall s, on_part ge m s -> R (sobj m s) -> ds_at m Q s) ->
  forall s, on_part ge m' s -> R (sobj m' s) -> ds_at m' Q s.
Proof.
  intros R Q X m m' n n' a a' obj c NX Hn Ha Ha' C0 C2 Hr L Gr HQ Old. pose proof (lay no so LY) as Hl.
  apply (grew_per (fun m0 s => R (sobj m0 s) -> ds_at m0 Q s) X m m' n n' a a' obj c NX Hn Ha Ha' L Gr); [ | | exact Old ].
  - intros i Hi KE. exact (slot_ds R Q m m' i KE).
  - intros i Hin (x1 & x2 & x3 & z1 & z2 & z3 & X1 & X2 & X3 & Z1 & Z2 & Z3 & Rx1 & Rx2 & Rx3 & Rz1 & Rz2 & Rz3 & _) _ b o0 E _. unfold srf_at in E.
    injection E as <- <-. exists x1, z1, x2, z2, x3, z3.
    pose proof (HQ x1 z1 x2 z2 x3 z3 Rx1 Rx2 Rx3 Rz1 Rz2 Rz3) as T. unfold SurfRead.near in *.
    repeat (split; [ apply s16_at; [ lia | lia | unfold SurfAdd.s16; lia | assumption ] | ]). exact T.
Qed.
Theorem grew_fat : forall X m m' n n' a a' obj c,
  (forall z, ~ X P z) -> n' <= 7000 -> 0 <= a -> a' <= 2300 -> -20000 <= c 0 <= 20000 -> -20000 <= c 2 <= 20000 -> 1 <= c 3 <= 2 ->
  lst ge P no so bnp bsp bna bsa bdp lo m n a ->
  grew ge P no so bnp bsp bna bsa bdp lo X m m' n n' a a' obj c ->
  (forall s, on_part ge m s -> fat_at m s) -> forall s, on_part ge m' s -> fat_at m' s.
Proof.
  intros X m m' n n' a a' obj c NX Hn Ha Ha' C0 C2 Hr L Gr Old. pose proof (lay no so LY) as Hl.
  apply (grew_per fat_at X m m' n n' a a' obj c NX Hn Ha Ha' L Gr); [ | | exact Old ].
  - intros i Hi KE. exact (slot_fat m m' i KE).
  - intros i Hin (x1 & x2 & x3 & z1 & z2 & z3 & X1 & X2 & X3 & Z1 & Z2 & Z3 & Rx1 & Rx2 & Rx3 & Rz1 & Rz2 & Rz3 & ny & Ly & Fy) b o0 E _. unfold srf_at in E.
    injection E as <- <-. exists x1, z1, x2, z2, x3, z3, ny. unfold SurfRead.near in *.
    repeat (split; [ apply s16_at; [ lia | lia | unfold SurfAdd.s16; lia | assumption ] | ]). split.
    + change (Mem.load Mfloat32 m' P (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr 32))) = Some (Vsingle ny)).
      assert (E : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr 32)) = S0 + 48 * i + 32).
      { rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; try reflexivity; change Ptrofs.max_unsigned with 4294967295;
          rewrite ?Ptrofs.unsigned_repr; try (change Ptrofs.max_unsigned with 4294967295); lia. }
      rewrite E. exact Ly.
    + unfold fat. destruct (_ =? 0) eqn:Z0; [ right | left; reflexivity ]. apply Fy. apply Z.eqb_eq in Z0. clear - Z0. lia.
Qed.

(* stores away from the loader's state keep everything *)
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Theorem quiet_sd : forall F m m' n a, lo <= n <= 7000 -> 0 <= a <= 2300 -> apart ge P F ->
  lst ge P no so bnp bsp bna bsa bdp lo m n a -> fr F m m' ->
  lst ge P no so bnp bsp bna bsa bdp lo m' n a /\ (ds ge m -> ds ge m') /\ forall pool k, off_box ge pool m k -> off_box ge pool m' k.
Proof.
  intros F m m' n a Hn Ha AX L H.
  pose proof (grew_quiet ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp lo F m m' n a (Vint Int.zero) (fun _ => 0) (proj1 Hn) AX L H) as Gr.
  assert (NX : forall z, ~ F P z) by (intros z I; exact (proj1 (AX _ _ I) eq_refl)).
  assert (T : forall Pr : mem -> val -> Prop, (forall i, same_slot m m' i -> Pr m (srf_at i) -> Pr m' (srf_at i)) ->
            (forall s, on_part ge m s -> Pr m s) -> forall s, on_part ge m' s -> Pr m' s).
  { intros Pr K. apply (grew_per Pr F m m' n n a a (Vint Int.zero) (fun _ => 0) NX (proj2 Hn) (proj1 Ha) (proj2 Ha) L Gr); [ intros i _; exact (K i) | intros i Hi; lia ]. }
  split; [ exact (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) | split ].
  - intros (A & B). split.
    + intros s O. apply (T (fun m0 s => True -> ds_at m0 aside s)); [ intros i KE; exact (slot_ds (fun _ => True) aside m m' i KE) | intros s0 O0 _; exact (A s0 O0) | exact O | exact I ].
    + apply (T fat_at); [ intros i KE; exact (slot_fat m m' i KE) | exact B ].
  - intros pool k. apply (T (fun m0 s => sobj m0 s = Some (OW.slot_v pool k) -> ds_at m0 outb s)).
    intros i KE. exact (slot_ds (fun v => v = Some (OW.slot_v pool k)) outb m m' i KE).
Qed.
End G.

(* ---- the level's places ---- *)
Lemma lid_near : forall x y z c x1 z1 x2 z2 x3 z3, In (x, y, z) OW.cannon_lid_xyz -> x <= c 0 <= x + 200 -> c 3 = 1 ->
  SurfRead.near c 0 x1 -> SurfRead.near c 0 x2 -> SurfRead.near c 0 x3 -> outb x1 z1 x2 z2 x3 z3 = true.
Proof.
  intros x y z c x1 z1 x2 z2 x3 z3 I. vm_compute in I. unfold SurfRead.near, outb.
  destruct I as [E | [E | []]]; injection E as <- <- <-; intros; apply orb_true_iff; [ right | left ];
    repeat (apply andb_true_intro; split); apply Z.leb_le; lia.
Qed.
Lemma box_near : forall x y z c x1 z1 x2 z2 x3 z3, In (x, y, z) OW.box_xyz -> c 0 = x -> c 2 = z -> c 3 = 2 ->
  SurfRead.near c 0 x1 -> SurfRead.near c 0 x2 -> SurfRead.near c 0 x3 -> SurfRead.near c 2 z1 -> SurfRead.near c 2 z2 -> SurfRead.near c 2 z3 -> aside x1 z1 x2 z2 x3 z3 = true.
Proof.
  intros x y z c x1 z1 x2 z2 x3 z3 I E0 E2 E3. vm_compute in I. unfold SurfRead.near, aside. rewrite E0, E2, E3. clear E0 E2 E3.
  repeat (destruct I as [E | I]; [ injection E as <- <- <-; intros; apply andb_true_intro; (split; [ | repeat (apply andb_true_intro; split); apply Z.leb_le; lia ]);
    first [ apply orb_true_iff; right; repeat (apply andb_true_intro; split); apply Z.leb_le; lia
          | apply orb_true_iff; left; apply orb_true_iff; right; repeat (apply andb_true_intro; split); apply Z.leb_le; lia
          | apply orb_true_iff; left; apply orb_true_iff; left; repeat (apply andb_true_intro; split); apply Z.leb_le; lia ] | ]).
  destruct I.
Qed.
Lemma lid_near_z : forall x y z c x1 z1 x2 z2 x3 z3, In (x, y, z) OW.cannon_lid_xyz -> x <= c 0 <= x + 200 -> c 2 = z -> c 3 = 1 ->
  SurfRead.near c 0 x1 -> SurfRead.near c 0 x2 -> SurfRead.near c 0 x3 -> SurfRead.near c 2 z1 -> SurfRead.near c 2 z2 -> SurfRead.near c 2 z3 -> aside x1 z1 x2 z2 x3 z3 = true.
Proof.
  intros x y z c x1 z1 x2 z2 x3 z3 I E0 E2 E3. vm_compute in I. unfold SurfRead.near, aside. rewrite E2, E3. clear E2 E3.
  destruct I as [E | [E | []]]; injection E as <- <- <-; intros; apply andb_true_intro; (split; [ | repeat (apply andb_true_intro; split); apply Z.leb_le; lia ]);
    first [ apply orb_true_iff; right; repeat (apply andb_true_intro; split); apply Z.leb_le; lia
          | apply orb_true_iff; left; apply orb_true_iff; left; repeat (apply andb_true_intro; split); apply Z.leb_le; lia ].
Qed.

Section LV.
Variable ge : genv.
Variables (P : block) (no so : ptrofs) (bnp bsp bna bsa bdp : block) (lo : Z).
Hypothesis LY : OW.pool_lay no so.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variables (X : reg) (m m' : mem) (n n' a a' : Z) (obj : val) (c : Z -> Z).
Hypothesis NX : forall z, ~ X P z.
Hypothesis Rn : n' <= 7000.
Hypothesis Ra : 0 <= a /\ a' <= 2300.
Hypothesis Rc : -20000 <= c 0 <= 20000 /\ -20000 <= c 2 <= 20000 /\ 1 <= c 3 <= 2.
Hypothesis L : lst ge P no so bnp bsp bna bsa bdp lo m n a.
Hypothesis Gr : grew ge P no so bnp bsp bna bsa bdp lo X m m' n n' a a' obj c.

(* a lid's load keeps every lid's off_box *)
Theorem lid_off : forall x y z pool k, In (x, y, z) OW.cannon_lid_xyz -> x <= c 0 <= x + 200 -> c 3 = 1 ->
  off_box ge pool m k -> off_box ge pool m' k.
Proof.
  intros x y z pool k I Hx E3. unfold off_box.
  apply (grew_ds ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo (fun v => v = Some (OW.slot_v pool k)) outb X m m' n n' a a' obj c NX Rn
           (proj1 Ra) (proj2 Ra) (proj1 Rc) (proj1 (proj2 Rc)) (proj2 (proj2 Rc)) L Gr).
  intros x1 z1 x2 z2 x3 z3 N1 N2 N3 _ _ _. exact (lid_near x y z c x1 z1 x2 z2 x3 z3 I Hx E3 N1 N2 N3).
Qed.
Lemma aside_keep : (forall x1 z1 x2 z2 x3 z3, SurfRead.near c 0 x1 -> SurfRead.near c 0 x2 -> SurfRead.near c 0 x3 -> SurfRead.near c 2 z1 -> SurfRead.near c 2 z2 -> SurfRead.near c 2 z3 -> aside x1 z1 x2 z2 x3 z3 = true) ->
  (forall s, on_part ge m s -> ds_at m aside s) -> forall s, on_part ge m' s -> ds_at m' aside s.
Proof.
  intros HQ Old s O.
  exact (grew_ds ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo (fun _ => True) aside X m m' n n' a a' obj c NX Rn
           (proj1 Ra) (proj2 Ra) (proj1 Rc) (proj1 (proj2 Rc)) (proj2 (proj2 Rc)) L Gr HQ (fun s0 O0 _ => Old s0 O0) s O I).
Qed.
Lemma fat_keep : (forall s, on_part ge m s -> fat_at m s) -> forall s, on_part ge m' s -> fat_at m' s.
Proof.
  exact (grew_fat ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo X m m' n n' a a' obj c NX Rn
           (proj1 Ra) (proj2 Ra) (proj1 Rc) (proj1 (proj2 Rc)) (proj2 (proj2 Rc)) L Gr).
Qed.
(* the whole of ds *)
Theorem box_ds : forall x y z, In (x, y, z) OW.box_xyz -> c 0 = x -> c 2 = z -> c 3 = 2 ->
  ds ge m -> ds ge m'.
Proof.
  intros x y z I E0 E2 E3 (A & B). split; [ apply aside_keep; [ | exact A ] | exact (fat_keep B) ]. intros x1 z1 x2 z2 x3 z3. exact (box_near x y z c x1 z1 x2 z2 x3 z3 I E0 E2 E3).
Qed.
Theorem lid_ds : forall x y z, In (x, y, z) OW.cannon_lid_xyz -> x <= c 0 <= x + 200 -> c 2 = z -> c 3 = 1 ->
  ds ge m -> ds ge m'.
Proof.
  intros x y z I E0 E2 E3 (A & B). split; [ apply aside_keep; [ | exact A ] | exact (fat_keep B) ]. intros x1 z1 x2 z2 x3 z3. exact (lid_near_z x y z c x1 z1 x2 z2 x3 z3 I E0 E2 E3).
Qed.
End LV.
