(* ======================================================================= *)
(* CeilFind (GOAL 2, 2026-12-06; spine via SquishData -> UmiSplit):        *)
(* find_ceil's *pceil and its returned height are PAIRED, proved from its  *)
(* generated Clight body (surface_collision.c) by big-step triples.        *)
(*                                                                          *)
(* fc_pair: what find_ceil stores into *pceil is NULL -- and then the      *)
(* returned height is 20000 -- or a surface on a CEILING list (slot 1 of a *)
(* partition cell) of the entry memory whose hit (CeilPair.fcl_hit16) at   *)
(* the s16 casts of posX / posZ is exactly the returned height.            *)
(*                                                                          *)
(* The body's shape: height = dynamicHeight = 20000; x/y/z := s16 casts;   *)
(* *pceil = NULL; out-of-bounds x or z returns height (20000); the dynamic *)
(* call stores into dynamicHeight, dynamicCeil := its result; the static   *)
(* call stores into height, ceil := its result; if (dynamicHeight <        *)
(* height) { ceil = dynamicCeil; height = dynamicHeight; } *pceil = ceil;  *)
(* return height.  A call that returns NULL stores nothing, and both of    *)
(* its targets still hold 20000 then ([CP]'s flags: the variable is still  *)
(* undefined).                                                             *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require surface_collision.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight CeilList CeilPair.
From SM64.Proofs.WMotRRequiresA Require CeilHeight.
Import ListNotations.

Ltac cidne := let HH := fresh in intro HH; cbv in HH; discriminate HH.
Ltac cnin := let H := fresh in intro H; cbv in H;
  repeat (destruct H as [H|H]; [discriminate H |]); exact H.
Ltac cinh := cbv; repeat (first [left; reflexivity | right]).

Local Notation SN := (Tstruct surface_collision._SurfaceNode noattr).
Local Notation SF := (Tstruct surface_collision._Surface noattr).
Local Notation c20000 := CeilHeight.c20000.

(* ---- the ceiling slot of a partition cell: [cellZ][cellX][1] ---- *)

Definition part1_e (pid : ident) : expr :=
  Ebinop Oadd
    (Ederef
      (Ebinop Oadd
        (Ederef
          (Ebinop Oadd
            (Evar pid (tarray (tarray (tarray SN 3) 16) 16))
            (Etempvar surface_collision._cellZ tshort)
            (tptr (tarray (tarray SN 3) 16)))
          (tarray (tarray SN 3) 16))
        (Etempvar surface_collision._cellX tshort)
        (tptr (tarray SN 3)))
      (tarray SN 3))
    (Econst_int (Int.repr 1) tint)
    (tptr SN).

Lemma ev_part1 : forall (ge : genv) e le m pid l o, cenv_has ge -> e ! pid = None ->
    eval_expr ge e le m (part1_e pid) (Vptr l o) ->
    exists iz ix, le ! surface_collision._cellZ = Some (Vint iz)
      /\ le ! surface_collision._cellX = Some (Vint ix) /\ Genv.find_symbol ge pid = Some l
      /\ o = Ptrofs.add (Ptrofs.add (Ptrofs.add Ptrofs.zero
              (Ptrofs.mul (Ptrofs.repr 384) (Ptrofs.of_ints iz)))
              (Ptrofs.mul (Ptrofs.repr 24) (Ptrofs.of_ints ix)))
              (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.repr 1))).
Proof.
  intros ge e le m pid l o HC Hn H. unfold part1_e in H.
  pose proof (sn_size ge HC) as S8.
  destruct (ev_padd _ _ _ _ _ _ _ _ _ _ _ H eq_refl eq_refl (arr_ev_deref _ _ _ _ _ _ _)) as (l1 & o1 & i0 & L1 & E0 & V1).
  inv L1.
  match goal with Hx : eval_expr _ _ _ _ (Ebinop _ _ (Etempvar surface_collision._cellX _) _) _ |- _ =>
  destruct (ev_padd _ _ _ _ _ _ _ _ _ _ _ Hx eq_refl eq_refl (arr_ev_deref _ _ _ _ _ _ _)) as (l2 & o2 & ix & L2 & EX & V2) end.
  inv L2.
  match goal with Hx : eval_expr _ _ _ _ (Ebinop _ _ (Etempvar surface_collision._cellZ _) _) _ |- _ =>
  destruct (ev_padd _ _ _ _ _ _ _ _ _ _ _ Hx eq_refl eq_refl (arr_ev_var _ _ _ _ _ _ _)) as (l3 & o3 & iz & L3 & EZ & V3) end.
  inv L3; [congruence |].
  inv V3. inv V2. injection V1 as -> ->.
  inv E0; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end].
  inv EX; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end].
  inv EZ; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end].
  exists iz, ix. split; [assumption | split; [assumption | split; [assumption |]]].
  unfold sn_ty in S8. cbn [sizeof] in S8 |- *. rewrite S8. reflexivity.
Qed.

Lemma part1_ofs : forall iz ix, (0 <= Int.signed iz < 16)%Z -> (0 <= Int.signed ix < 16)%Z ->
    Ptrofs.add (Ptrofs.add (Ptrofs.add Ptrofs.zero
      (Ptrofs.mul (Ptrofs.repr 384) (Ptrofs.of_ints iz)))
      (Ptrofs.mul (Ptrofs.repr 24) (Ptrofs.of_ints ix)))
      (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.repr 1)))
    = Ptrofs.repr (384 * Int.signed iz + 24 * Int.signed ix + 8).
Proof.
  intros iz ix Z X.
  assert (M : Ptrofs.max_unsigned = 4294967295%Z) by reflexivity.
  assert (R : forall k, (0 <= k <= 100000)%Z -> Ptrofs.unsigned (Ptrofs.repr k) = k)
    by (intros k Hk; apply Ptrofs.unsigned_repr; lia).
  unfold Ptrofs.of_ints, Ptrofs.add, Ptrofs.mul.
  change (Int.signed (Int.repr 1)) with 1%Z.
  rewrite Ptrofs.unsigned_zero, (R 384), (R 24), (R 8), (R 1), (R (Int.signed iz)), (R (Int.signed ix))
    by lia.
  rewrite (R (384 * Int.signed iz)) by lia. rewrite (R (24 * Int.signed ix)) by lia.
  rewrite (R (0 + 384 * Int.signed iz)) by lia.
  rewrite (R (0 + 384 * Int.signed iz + 24 * Int.signed ix)) by lia.
  rewrite (R (8 * 1)) by lia. f_equal; lia.
Qed.

(* the s16 cast, cast on to int: itself, and an s16 int *)
Lemma ycast_int : forall v x M, sem_cast (ycast v) tshort tint M = Some x -> x = ycast v /\ s16v x.
Proof.
  intros v x M H. unfold ycast in *. destruct v; cbn in H; try discriminate H.
  destruct (Float32.to_int f) as [i|]; cbn in H; [| discriminate H].
  injection H as <-. split; [reflexivity |].
  exists (Int.sign_ext 16 (Int.sign_ext 16 i)). split; [reflexivity |].
  rewrite !Int.sign_ext_idem by (cbn; lia). reflexivity.
Qed.

Lemma aload_other : forall (ge : genv) ty M b ofs bf v M' ch b' z,
    assign_loc ge ty M b ofs bf v M' -> b' <> b -> Mem.load ch M' b' z = Mem.load ch M b' z.
Proof.
  intros ge ty M b ofs bf v M' ch b' z Ha Hn. inv Ha.
  - cbn [Mem.storev] in *. eapply Mem.load_store_other; [eassumption | left; exact Hn].
  - eapply Mem.load_storebytes_other; [eassumption | left; exact Hn].
  - match goal with Hs : ?T |- _ => lazymatch T with context [store_bitfield] => inv Hs end end.
    eapply Mem.load_store_other; [eassumption | left; exact Hn].
Qed.

(* the identifiers the invariant tracks *)
Definition trk : list ident :=
  [surface_collision._pceil; surface_collision._posX; surface_collision._posZ;
   surface_collision._x; surface_collision._z; surface_collision._surfaceList;
   surface_collision._cellX; surface_collision._cellZ; surface_collision._ceil;
   surface_collision._dynamicCeil].

Section CF.
Variable ge : genv.
Variables bH bD bpf : block.
Variable opf : ptrofs.
Variable mb : mem.
Variables xa za : val.
Hypothesis HC : cenv_has ge.
Hypothesis Hcpin : fcl_pinned ge.
Hypothesis HHD : bH <> bD.
Hypothesis HpH : bpf <> bH.
Hypothesis HpD : bpf <> bD.
Hypothesis Hgl : forall b, Genv.find_symbol ge surface_collision._gNumCalls = Some b ->
  b <> bH /\ b <> bD /\ b <> bpf.
(* the blocks find_ceil writes *)
Definition Wc (b : block) : Prop := b = bH \/ b = bD \/ b = bpf \/ is_static_c ge b.
Hypothesis Hpart : forall id bp, In id part_ids -> Genv.find_symbol ge id = Some bp -> ~ Wc bp.
Hypothesis Hwf : forall hd, part_head ge mb hd -> wf_list mb Wc hd.
Hypothesis Hsurf : forall hd s, part_head ge mb hd -> on_list mb hd s ->
  exists b o, s = Vptr b o /\ ~ Wc b.
Local Notation e := (ffe bH bD).

Lemma Hgl2 : forall b, Genv.find_symbol ge surface_collision._gNumCalls = Some b -> b <> bH /\ b <> bD.
Proof. intros b H. destruct (Hgl b H) as (A & B & _). auto. Qed.

(* a ceiling-list surface of mb, hit at the s16 casts of posX / posZ *)
Definition HitS (s : val) (h : float32) : Prop :=
  exists hd, ceil_head ge mb hd /\ on_list mb hd s /\ fcl_hit16 mb s (ycast xa) (ycast za) h.
(* a ceiling variable / its height: unset or NULL with 20000, or a hit *)
Definition PairH (v : val) (h : float32) : Prop :=
  ((v = Vundef \/ v = Vint Int.zero) /\ h = c20000) \/ HitS v h.
Definition PairC (v : val) (b : block) (M : mem) : Prop :=
  exists h, Mem.load Mfloat32 M b 0 = Some (Vsingle h) /\ PairH v h.

Definition CP (ini dv cv : bool) (pf : nat) (le : temp_env) (M : mem) : Prop :=
  le ! surface_collision._pceil = Some (Vptr bpf opf)
  /\ le ! surface_collision._posX = Some xa
  /\ le ! surface_collision._posZ = Some za
  /\ (forall v, le ! surface_collision._x = Some v -> v = Vundef \/ v = ycast xa)
  /\ (forall v, le ! surface_collision._z = Some v -> v = Vundef \/ v = ycast za)
  /\ (forall v, le ! surface_collision._surfaceList = Some v -> v = Vundef \/ ceil_head ge mb v)
  /\ (forall c v, (c = surface_collision._cellX \/ c = surface_collision._cellZ) -> le ! c = Some v ->
       v = Vundef \/ exists i, v = Vint i /\ (0 <= Int.signed i < 16)%Z)
  /\ (forall ch b z, ~ Wc b -> Mem.load ch M b z = Mem.load ch mb b z)
  /\ (ini = true -> forall v, le ! surface_collision._ceil = Some v -> PairC v bH M)
  /\ (ini = true -> forall v, le ! surface_collision._dynamicCeil = Some v -> PairC v bD M)
  /\ (dv = true -> le ! surface_collision._dynamicCeil = Some Vundef)
  /\ (dv = false -> forall v, le ! surface_collision._dynamicCeil = Some v -> v <> Vundef)
  /\ (cv = true -> le ! surface_collision._ceil = Some Vundef)
  /\ (cv = false -> forall v, le ! surface_collision._ceil = Some v -> v <> Vundef)
  /\ (pf = 1%nat -> forall f, Mem.load Mint32 M bpf (Ptrofs.unsigned opf) = Some f -> f = Vint Int.zero)
  /\ (pf = 2%nat -> forall f, Mem.load Mint32 M bpf (Ptrofs.unsigned opf) = Some f ->
        f <> Vundef /\ PairC f bH M).

Definition RC (out : outcome) (M : mem) : Prop :=
  forall v ty, out = Out_return (Some (v, ty)) -> ty = tfloat /\
    forall f, Mem.load Mint32 M bpf (Ptrofs.unsigned opf) = Some f ->
      exists h, v = Vsingle h /\ f <> Vundef /\ PairH f h.

Lemma HitS_ptr : forall s h, HitS s h -> exists b o, s = Vptr b o.
Proof.
  intros s h (_ & _ & _ & ((bs & os & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _) & _)).
  eauto.
Qed.

(* the components a step leaves alone *)
Ltac cp_kept :=
  unfold CP; repeat match goal with |- _ /\ _ => split end;
  try assumption;
  try (let H := fresh in intros H; discriminate H);
  try (repeat (rewrite PTree.gso by cidne); assumption);
  try (let H := fresh in intros H; repeat (rewrite PTree.gso by cidne); eauto; fail);
  try (let v := fresh "v" in let Hv := fresh "Hv" in intros v Hv;
       repeat (rewrite PTree.gso in Hv by cidne); eauto; fail);
  try (let Hi := fresh "Hi" in let v := fresh "v" in let Hv := fresh "Hv" in intros Hi v Hv;
       repeat (rewrite PTree.gso in Hv by cidne); eauto; fail);
  try (let c := fresh "c" in let v := fresh "v" in let Hc := fresh "Hc" in let Hv := fresh "Hv" in
       intros c v Hc Hv; repeat (rewrite PTree.gso in Hv by (destruct Hc as [-> | ->]; cidne)); eauto; fail).

Lemma CP_set_other : forall ini dv cv pf x a R, ~ In x trk ->
    trh ge e (CP ini dv cv pf) (Sset x a) (CP ini dv cv pf) R.
Proof.
  intros ini dv cv pf x a R Hn. apply trh_set. intros le M v HI _.
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  assert (G : forall i, In i trk -> forall w, (PTree.set x v le) ! i = Some w -> le ! i = Some w)
    by (intros i Hi w Hw; rewrite PTree.gso in Hw by (intros ->; contradiction); exact Hw).
  assert (G' : forall i w, In i trk -> le ! i = Some w -> (PTree.set x v le) ! i = Some w)
    by (intros i w Hi Hw; rewrite PTree.gso by (intros ->; contradiction); exact Hw).
  split; [apply G'; [cinh | exact P] |].
  split; [apply G'; [cinh | exact X1] |].
  split; [apply G'; [cinh | exact Z1] |].
  split; [intros w Hw; apply X2; apply G; [cinh | exact Hw] |].
  split; [intros w Hw; apply Z2; apply G; [cinh | exact Hw] |].
  split; [intros w Hw; apply SL; apply G; [cinh | exact Hw] |].
  split; [intros c w Hc Hw; apply (CE c w Hc); apply (G c ltac:(destruct Hc as [-> | ->]; cinh)); exact Hw |].
  split; [exact MF |].
  split; [intros Hi w Hw; apply (B7c Hi); apply G; [cinh | exact Hw] |].
  split; [intros Hi w Hw; apply (B7d Hi); apply G; [cinh | exact Hw] |].
  split; [intros Hd; apply G'; [cinh | exact (DVt Hd)] |].
  split; [intros Hd w Hw; apply (DVf Hd); apply G; [cinh | exact Hw] |].
  split; [intros Hd; apply G'; [cinh | exact (CVt Hd)] |].
  split; [intros Hd w Hw; apply (CVf Hd); apply G; [cinh | exact Hw] |].
  split; assumption.
Qed.

(* s16 x = (s16) posX; s16 z = (s16) posZ *)
Lemma ev_xz : forall le M p w v,
    le ! p = Some w ->
    eval_expr ge e le M (Ecast (Ecast (Etempvar p tfloat) tshort) tshort) v -> v = ycast w.
Proof.
  intros le M p w v Hp Hev.
  inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end].
  match goal with Hk : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
    inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar p _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hx : le ! p = Some ?w' |- _ => rewrite Hp in Hx; injection Hx as <- end.
  cbn [typeof] in *.
  match goal with H1 : sem_cast _ tfloat tshort _ = Some ?v1,
                  H2 : sem_cast ?v1 tshort tshort _ = Some _ |- _ =>
    exact (ycast_ok _ _ _ _ _ H1 H2) end.
Qed.

Lemma CP_set_x : forall ini dv cv pf R,
    trh ge e (CP ini dv cv pf)
      (Sset surface_collision._x (Ecast (Ecast (Etempvar surface_collision._posX tfloat) tshort) tshort))
      (CP ini dv cv pf) R.
Proof.
  intros ini dv cv pf R. apply trh_set. intros le M v HI Hev.
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  pose proof (ev_xz _ _ _ _ _ X1 Hev) as ->.
  cp_kept.
  all: intros w Hw; rewrite PTree.gss in Hw; injection Hw as <-; right; reflexivity.
Qed.

Lemma CP_set_z : forall ini dv cv pf R,
    trh ge e (CP ini dv cv pf)
      (Sset surface_collision._z (Ecast (Ecast (Etempvar surface_collision._posZ tfloat) tshort) tshort))
      (CP ini dv cv pf) R.
Proof.
  intros ini dv cv pf R. apply trh_set. intros le M v HI Hev.
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  pose proof (ev_xz _ _ _ _ _ Z1 Hev) as ->.
  cp_kept.
  all: intros w Hw; rewrite PTree.gss in Hw; injection Hw as <-; right; reflexivity.
Qed.

Lemma CP_set_cell : forall ini dv cv pf c t R,
    (c = surface_collision._cellX \/ c = surface_collision._cellZ) ->
    trh ge e (CP ini dv cv pf) (Sset c (cell_e t)) (CP ini dv cv pf) R.
Proof.
  intros ini dv cv pf c t R Hc. apply trh_set. intros le M v HI Hev.
  destruct (ev_cellidx _ _ _ _ _ _ Hev) as (i & -> & Ri).
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  destruct Hc as [-> | ->]; cp_kept.
  all: intros c' w Hc' Hw;
    match goal with Hw : (PTree.set ?c0 _ _) ! c' = Some w |- _ =>
      destruct (peq c' c0) as [-> | Hne];
      [rewrite PTree.gss in Hw; injection Hw as <-; right; eauto
      | rewrite PTree.gso in Hw by exact Hne; eauto] end.
Qed.

Lemma CP_set_sl : forall ini dv cv pf pid R, In pid part_ids ->
    trh ge e (CP ini dv cv pf)
      (Sset surface_collision._surfaceList
         (Efield (Ederef (part1_e pid) SN) surface_collision._next (tptr SN)))
      (CP ini dv cv pf) R.
Proof.
  intros ini dv cv pf pid R Hin. apply trh_set. intros le M v HI Hev.
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  destruct (deref_field ge e le M (part1_e pid) surface_collision._SurfaceNode surface_collision._next
              (tptr SN) v SN_NEXT
              (fun co Hc => proj1 (sn_offsets_ge ge co HC Hc)) eq_refl Hev) as (l & ofs & HA & Hld).
  assert (Hne : e ! pid = None)
    by (apply ffe_other; destruct Hin as [<- | [<- | []]]; cidne).
  destruct (ev_part1 ge e le M pid l ofs HC Hne HA) as (iz & ix & Hz & Hx & Hs & ->).
  destruct (CE _ _ (or_intror eq_refl) Hz) as [Ez | (iz' & Ez & Rz)]; [discriminate Ez |].
  injection Ez as <-.
  destruct (CE _ _ (or_introl eq_refl) Hx) as [Ex | (ix' & Ex & Rx)]; [discriminate Ex |].
  injection Ex as <-.
  rewrite (part1_ofs iz ix Rz Rx) in Hld. unfold SN_NEXT in Hld. rewrite Ptrofs.add_zero in Hld.
  pose proof (Hpart pid l Hin Hs) as Nw.
  cp_kept.
  all: intros w Hw; rewrite PTree.gss in Hw; injection Hw as <-; right;
    exists pid, l, (Int.signed iz), (Int.signed ix).
  split; [exact Hin | split; [exact Hs | split; [lia | split; [lia |]]]].
  cbn [Mem.loadv] in *. rewrite <- (MF _ _ _ Nw). exact Hld.
Qed.

(* the two initial stores of 20000 *)
Lemma st20000 : forall le M x b bb ofs bf v v' M',
    (x = surface_collision._height /\ b = bH) \/ (x = surface_collision._dynamicHeight /\ b = bD) ->
    eval_lvalue ge e le M (Evar x tfloat) bb ofs bf ->
    eval_expr ge e le M (Econst_int (Int.repr 20000) tint) v ->
    sem_cast v tint tfloat M = Some v' ->
    assign_loc ge tfloat M bb ofs bf v' M' ->
    Mem.store Mfloat32 M b 0 (Vsingle c20000) = Some M'.
Proof.
  intros le M x b bb ofs bf v v' M' Hx Hl Hk Hc Ha.
  destruct (CeilHeight.lv_var ge bH bD bpf HHD HpH HpD
              Hgl2 _ _ _ _ _ _ _ _ Hx Hl)
    as (-> & -> & ->).
  inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end].
  cbn in Hc. inv Hc.
  inv Ha; cbn in *; try discriminate.
  match goal with Hm : By_value _ = By_value _ |- _ => inv Hm end.
  match goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ => exact Hs end.
Qed.

Definition Q1 (le : temp_env) (M : mem) : Prop :=
  CP false true true 0 le M /\ Mem.load Mfloat32 M bH 0 = Some (Vsingle c20000).

Lemma CP_init_h : forall R,
    trh ge e (CP false true true 0)
      (Sassign (Evar surface_collision._height tfloat) (Econst_int (Int.repr 20000) tint)) Q1 R.
Proof.
  intros R le M t le' M' out HI H. inv H. left. split; [reflexivity |].
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _, Hk : eval_expr _ _ _ _ _ _,
                  Hc : sem_cast _ _ _ _ = Some _, Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    rename Hl into Hl'; rename Hk into Hk'; rename Hc into Hc'; rename Ha into Ha' end.
  cbn [typeof] in *.
  pose proof (st20000 _ _ _ bH _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hl' Hk' Hc' Ha') as S.
  clear Hl' Hk' Hc' Ha'.
  assert (K : forall ch b' z, b' <> bH -> Mem.load ch M' b' z = Mem.load ch M b' z)
    by (intros ch b' z Hb; eapply Mem.load_store_other; [exact S | left; exact Hb]).
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  split; [| rewrite (Mem.load_store_same _ _ _ _ _ _ S); reflexivity].
  cp_kept.
  all: intros ch b' z Nw; rewrite K by (intros ->; apply Nw; left; reflexivity); exact (MF _ _ _ Nw).
Qed.

Lemma CP_init_d : forall R,
    trh ge e Q1
      (Sassign (Evar surface_collision._dynamicHeight tfloat) (Econst_int (Int.repr 20000) tint))
      (CP true true true 0) R.
Proof.
  intros R le M t le' M' out (HI & LH) H. inv H. left. split; [reflexivity |].
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _, Hk : eval_expr _ _ _ _ _ _,
                  Hc : sem_cast _ _ _ _ = Some _, Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    rename Hl into Hl'; rename Hk into Hk'; rename Hc into Hc'; rename Ha into Ha' end.
  cbn [typeof] in *.
  pose proof (st20000 _ _ _ bD _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) Hl' Hk' Hc' Ha') as S.
  clear Hl' Hk' Hc' Ha'.
  assert (K : forall ch b' z, b' <> bD -> Mem.load ch M' b' z = Mem.load ch M b' z)
    by (intros ch b' z Hb; eapply Mem.load_store_other; [exact S | left; exact Hb]).
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  pose proof (CVt eq_refl) as Cu. pose proof (DVt eq_refl) as Du.
  cp_kept.
  all: first
    [ solve [intros ch b' z Nw; rewrite K by (intros ->; apply Nw; right; left; reflexivity);
             exact (MF _ _ _ Nw)]
    | solve [intros _ w Hw; rewrite Cu in Hw; injection Hw as <-; exists c20000;
             rewrite K by exact HHD; split; [exact LH | left; auto]]
    | solve [intros _ w Hw; rewrite Du in Hw; injection Hw as <-; exists c20000;
             rewrite (Mem.load_store_same _ _ _ _ _ _ S); split; [reflexivity | left; auto]] ].
Qed.

(* *pceil := NULL / := ceil *)
Definition pc_lhs : expr :=
  Ederef (Etempvar surface_collision._pceil (tptr (tptr SF))) (tptr SF).

Lemma pc_exec : forall ini dv cv pf rhs le M t le' M' out,
    CP ini dv cv pf le M -> exec_stmt function_entry2 ge e le M (Sassign pc_lhs rhs) t le' M' out ->
    out = Out_normal /\ le' = le /\ exists v v', eval_expr ge e le M rhs v
      /\ sem_cast v (typeof rhs) (tptr SF) M = Some v'
      /\ Mem.store Mint32 M bpf (Ptrofs.unsigned opf) v' = Some M'.
Proof.
  intros ini dv cv pf rhs le M t le' M' out (Hp & _) H. inv H.
  split; [reflexivity | split; [reflexivity |]].
  match goal with Hl : eval_lvalue _ _ _ _ pc_lhs _ _ _ |- _ => unfold pc_lhs in Hl; inv Hl end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hx : _ ! surface_collision._pceil = Some (Vptr ?l _) |- _ =>
    lazymatch l with bpf => fail | _ => rewrite Hp in Hx; inv Hx end end.
  unfold pc_lhs in *. cbn [typeof] in *.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha; cbn in *; try discriminate end.
  match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  do 2 eexists. split; [eassumption | split; [eassumption | eassumption]].
Qed.

Lemma CP_pf_null : forall dv cv R,
    trh ge e (CP true dv cv 0)
      (Sassign pc_lhs (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))) (CP true dv cv 1) R.
Proof.
  intros dv cv R le M t le' M' out HI H.
  destruct (pc_exec _ _ _ _ _ _ _ _ _ _ _ HI H) as (-> & -> & v & v' & Hev & Hc & Hs).
  left. split; [reflexivity |].
  inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end].
  match goal with Hk : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hc1 : sem_cast (Vint _) _ _ _ = Some _ |- _ => cbn in Hc1; injection Hc1 as <- end.
  cbn in Hc. injection Hc as <-.
  assert (K : forall ch b' z, b' <> bpf -> Mem.load ch M' b' z = Mem.load ch M b' z)
    by (intros ch b' z Hb; eapply Mem.load_store_other; [exact Hs | left; exact Hb]).
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  cp_kept.
  all: first
    [ solve [intros ch b' z Nw; rewrite K by (intros ->; apply Nw; right; right; left; reflexivity);
             exact (MF _ _ _ Nw)]
    | solve [intros _ w Hw; destruct (B7c eq_refl w Hw) as (h & Lh & Ph); exists h;
             rewrite K by exact (not_eq_sym HpH); auto]
    | solve [intros _ w Hw; destruct (B7d eq_refl w Hw) as (h & Lh & Ph); exists h;
             rewrite K by exact (not_eq_sym HpD); auto]
    | solve [intros _ f Hl; rewrite (Mem.load_store_same _ _ _ _ _ _ Hs) in Hl; injection Hl as <-;
             reflexivity] ].
Qed.

Lemma CP_pf_ceil : forall dv R,
    trh ge e (CP true dv false 1)
      (Sassign pc_lhs (Etempvar surface_collision._ceil (tptr SF))) (CP true dv false 2) R.
Proof.
  intros dv R le M t le' M' out HI H.
  destruct (pc_exec _ _ _ _ _ _ _ _ _ _ _ HI H) as (-> & -> & v & v' & Hev & Hc & Hs).
  left. split; [reflexivity |].
  inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end].
  cbn [typeof] in Hc. apply cast_ptr_same in Hc. subst v'.
  assert (K : forall ch b' z, b' <> bpf -> Mem.load ch M' b' z = Mem.load ch M b' z)
    by (intros ch b' z Hb; eapply Mem.load_store_other; [exact Hs | left; exact Hb]).
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  match goal with Hx : le ! surface_collision._ceil = Some v |- _ =>
    pose proof (B7c eq_refl v Hx) as Pv; pose proof (CVf eq_refl v Hx) as Nv end.
  cp_kept.
  all: first
    [ solve [intros ch b' z Nw; rewrite K by (intros ->; apply Nw; right; right; left; reflexivity);
             exact (MF _ _ _ Nw)]
    | solve [intros _ w Hw; destruct (B7c eq_refl w Hw) as (h & Lh & Ph); exists h;
             rewrite K by exact (not_eq_sym HpH); auto]
    | solve [intros _ w Hw; destruct (B7d eq_refl w Hw) as (h & Lh & Ph); exists h;
             rewrite K by exact (not_eq_sym HpD); auto]
    | idtac ].
  all: intros _ f Hl; rewrite (Mem.load_store_same _ _ _ _ _ _ Hs) in Hl; injection Hl as <-;
    destruct Pv as (h & Lh & [(E & ->) | Hh]);
    [ destruct E as [-> | ->]; [contradiction |];
      split; [discriminate |]; exists c20000; rewrite K by exact (not_eq_sym HpH);
      split; [exact Lh | left; split; [right; reflexivity | reflexivity]]
    | destruct (HitS_ptr _ _ Hh) as (bb & oo & ->);
      cbn [Val.load_result Archi.ptr64];
      split; [discriminate |]; exists h; rewrite K by exact (not_eq_sym HpH);
      split; [exact Lh | right; exact Hh] ].
Qed.

(* the gNumCalls.ceil increment *)
Lemma CP_ncalls : forall ini dv cv pf rhs R,
    trh ge e (CP ini dv cv pf)
      (Sassign (Efield (Evar surface_collision._gNumCalls (Tstruct surface_collision._NumTimesCalled noattr))
                  surface_collision._ceil tshort) rhs)
      (CP ini dv cv pf) R.
Proof.
  intros ini dv cv pf rhs R. apply trh_assign. intros le M b ofs bf v v' M' HI Hl _ _ Ha.
  destruct (lv_calls_ceil ge bH bD HC _ _ _ _ _ Hl) as (Hs & _ & _).
  destruct (Hgl b Hs) as (N1 & N2 & N3).
  pose proof (fun ch b' z Hn => aload_other _ _ _ _ _ _ _ _ ch b' z Ha Hn) as K.
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  cp_kept.
  all: first
    [ solve [intros ch b' z Nw; rewrite K by (intros ->; apply Nw; right; right; right;
                                     exists surface_collision._gNumCalls; split; [left; reflexivity | exact Hs]);
             exact (MF _ _ _ Nw)]
    | solve [intros Hi w Hw; destruct (B7c Hi w Hw) as (h & Lh & Ph); exists h; rewrite K by congruence; auto]
    | solve [intros Hi w Hw; destruct (B7d Hi w Hw) as (h & Lh & Ph); exists h; rewrite K by congruence; auto]
    | solve [intros Hp f Hf; apply (PF1 Hp); rewrite <- (K _ _ _ (not_eq_sym N3)); exact Hf]
    | solve [intros Hp f Hf; rewrite K in Hf by congruence; destruct (PF2 Hp f Hf) as (Nf & h & Lh & Ph);
             split; [exact Nf |]; exists h; rewrite K by congruence; auto] ].
Qed.

(* t := height; return t *)
Lemma CP_ret : forall dv cv pf tk,
    ((pf = 1%nat /\ cv = true) \/ pf = 2%nat) ->
    forall Q, trh ge e (CP true dv cv pf)
      (Ssequence (Sset tk (Evar surface_collision._height tfloat))
         (Sreturn (Some (Etempvar tk tfloat)))) Q RC.
Proof.
  intros dv cv pf tk Hph Q le M t le' M' out HI H.
  inv H; [| match goal with H1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
             inv H1; contradiction end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  right. split; [discriminate |].
  intros vr tyr Ho. injection Ho as <- <-. split; [reflexivity |].
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hx : (PTree.set _ _ _) ! _ = Some _ |- _ => rewrite PTree.gss in Hx; injection Hx as <- end.
  match goal with Hd : eval_expr _ _ _ _ (Evar surface_collision._height _) ?w |- _ =>
    pose proof (CeilHeight.ev_var ge bH bD bpf HHD HpH HpD
                  Hgl2 _ _ _ _ _
                  (or_introl (conj eq_refl eq_refl)) Hd) as Lw end.
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  intros f Hf. destruct Hph as [(-> & ->) | ->].
  - rewrite (PF1 eq_refl f Hf).
    destruct (B7c eq_refl _ (CVt eq_refl)) as (h & Lh & [(_ & ->) | Hh]).
    + rewrite Lw in Lh. injection Lh as ->. exists c20000.
      split; [reflexivity | split; [discriminate | left; split; [right |]; reflexivity]].
    + destruct (HitS_ptr _ _ Hh) as (bb & oo & E). discriminate E.
  - destruct (PF2 eq_refl f Hf) as (Nf & h & Lh & Ph).
    rewrite Lw in Lh. injection Lh as ->. exists h. auto.
Qed.

(* a find_ceil_from_list call into &loc *)
Lemma CP_call : forall ini dv cv pf tk tres cc loc bL le M t le' M' out,
    ((loc = surface_collision._height /\ bL = bH)
     \/ (loc = surface_collision._dynamicHeight /\ bL = bD)) ->
    CP ini dv cv pf le M ->
    exec_stmt function_entry2 ge e le M
      (Scall (Some tk)
         (Evar surface_collision._find_ceil_from_list
            (Tfunction [tptr SN; tint; tint; tint; tptr tfloat] tres cc))
         [Etempvar surface_collision._surfaceList (tptr SN);
          Etempvar surface_collision._x tshort; Etempvar surface_collision._y tshort;
          Etempvar surface_collision._z tshort; Eaddrof (Evar loc tfloat) (tptr tfloat)])
      t le' M' out ->
    out = Out_normal /\ exists fl, le' = PTree.set tk fl le
      /\ ((M' = M /\ fl = Vint Int.zero)
          \/ exists h, Mem.store Mfloat32 M bL 0 (Vsingle h) = Some M' /\ HitS fl h).
Proof.
  intros ini dv cv pf tk tres cc loc bL le M t le' M' out Hloc HI H.
  assert (Hn : e ! surface_collision._find_ceil_from_list = None) by (apply ffe_other; cidne).
  destruct (fclx_call _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hcpin Hn H)
    as (node & x & y & z & ph & fl0 & Hargs & -> & -> & Hres).
  split; [reflexivity |]. exists fl0. split; [reflexivity |].
  destruct Hres as [(-> & ->) | (Hon & h & Hstv & Hhit)]; [left; auto | right].
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & _).
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  (* the list head: a ceiling head of mb *)
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_collision._surfaceList _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : sem_cast _ (typeof (Etempvar surface_collision._surfaceList _)) _ _ = Some _ |- _ =>
    cbn [typeof] in Hc; apply cast_ptr_same in Hc; subst end.
  match goal with Hx : le ! surface_collision._surfaceList = Some _ |- _ =>
    destruct (SL _ Hx) as [-> | FH] end.
  { inv Hon. }
  pose proof (ceil_head_part _ _ _ FH) as PH.
  pose proof (ol_transfer _ _ _ (Hwf _ PH) M _ (fun b z Nw => MF Mint32 b z Nw) Hon) as OL.
  destruct (Hsurf _ _ PH OL) as (bs & os & -> & Nws).
  (* x and z: the s16 casts *)
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_collision._x _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hx : le ! surface_collision._x = Some ?w,
                  Hc : sem_cast ?w (typeof (Etempvar surface_collision._x _)) tint _ = Some _ |- _ =>
    destruct (X2 _ Hx) as [-> | ->]; [cbn in Hc; discriminate Hc |];
    cbn [typeof] in Hc; destruct (ycast_int _ _ _ Hc) as (-> & Sx) end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_collision._z _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hx : le ! surface_collision._z = Some ?w,
                  Hc : sem_cast ?w (typeof (Etempvar surface_collision._z _)) tint _ = Some _ |- _ =>
    destruct (Z2 _ Hx) as [-> | ->]; [cbn in Hc; discriminate Hc |];
    cbn [typeof] in Hc; destruct (ycast_int _ _ _ Hc) as (-> & Sz) end.
  (* ph = &loc *)
  match goal with Ha : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ =>
    inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    destruct (CeilHeight.lv_var ge bH bD bpf HHD HpH HpD
                Hgl2 _ _ loc bL _ _ _ _
                ltac:(destruct Hloc as [(-> & ->) | (-> & ->)]; [left | right]; auto) Hl)
      as (-> & -> & _) end.
  match goal with Hc : sem_cast _ (typeof (Eaddrof _ _)) _ _ = Some _ |- _ =>
    cbn [typeof] in Hc; apply cast_ptr_same in Hc; subst end.
  cbn [Mem.storev] in Hstv. rewrite Ptrofs.unsigned_zero in Hstv.
  exists h. split; [exact Hstv |].
  eexists. split; [exact FH | split; [exact OL |]].
  apply (fcl_hit_transfer M mb bs os _ _ h (fun ch z => MF ch bs z Nws)).
  exact (conj Hhit (conj Sx Sz)).
Qed.

(* call + take: dynamicCeil := the dynamic list's result *)
Lemma CP_take_d : forall cv tk tres cc ty R, ~ In tk trk ->
    trh ge e (CP true true cv 1)
      (Ssequence
        (Scall (Some tk)
           (Evar surface_collision._find_ceil_from_list
              (Tfunction [tptr SN; tint; tint; tint; tptr tfloat] tres cc))
           [Etempvar surface_collision._surfaceList (tptr SN);
            Etempvar surface_collision._x tshort; Etempvar surface_collision._y tshort;
            Etempvar surface_collision._z tshort;
            Eaddrof (Evar surface_collision._dynamicHeight tfloat) (tptr tfloat)])
        (Sset surface_collision._dynamicCeil (Etempvar tk ty)))
      (CP true false cv 1) R.
Proof.
  intros cv tk tres cc ty R Ntk le M t le' M' out HI H.
  inv H; [| match goal with H1 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
             destruct (CP_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) HI H1)
               as (E & _); contradiction end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ =>
    destruct (CP_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) HI H1)
      as (_ & fl & -> & Hr) end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hx : (PTree.set _ _ _) ! tk = Some _ |- _ => rewrite PTree.gss in Hx; injection Hx as <- end.
  left. split; [reflexivity |].
  assert (Ntr : forall i, In i trk -> i <> tk) by (intros i Hi E; subst; contradiction).
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  pose proof (DVt eq_refl) as Du.
  destruct (B7d eq_refl _ Du) as (h0 & L0 & [(_ & ->) | Hh0]);
    [| destruct (HitS_ptr _ _ Hh0) as (bb & oo & E); discriminate E].
  destruct Hr as [(-> & ->) | (h & Hst & Hh)].
  - (* NULL: memory unchanged, dynamicHeight still 20000 *)
    split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact P |].
    split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact X1 |].
    split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact Z1 |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros c w Hc Hw; rewrite PTree.gso in Hw by (destruct Hc as [-> | ->]; cidne);
            rewrite PTree.gso in Hw by (apply Ntr; destruct Hc as [-> | ->]; cinh); eauto |].
    split; [exact MF |].
    split; [intros _ w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros _ w Hw; rewrite PTree.gss in Hw; injection Hw as <-; exists c20000;
            split; [exact L0 | left; split; [right |]; reflexivity] |].
    split; [intros E; discriminate E |].
    split; [intros _ w Hw; rewrite PTree.gss in Hw; injection Hw as <-; discriminate |].
    split; [intros Hc; rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact (CVt Hc) |].
    split; [intros Hc w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [exact PF1 | exact PF2].
  - (* a hit: stored into dynamicHeight *)
    assert (K : forall ch b' z, b' <> bD -> Mem.load ch M' b' z = Mem.load ch M b' z)
      by (intros ch b' z Hb; eapply Mem.load_store_other; [exact Hst | left; exact Hb]).
    split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact P |].
    split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact X1 |].
    split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact Z1 |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros c w Hc Hw; rewrite PTree.gso in Hw by (destruct Hc as [-> | ->]; cidne);
            rewrite PTree.gso in Hw by (apply Ntr; destruct Hc as [-> | ->]; cinh); eauto |].
    split; [intros ch b' z Nw; rewrite K by (intros ->; apply Nw; right; left; reflexivity);
            exact (MF _ _ _ Nw) |].
    split; [intros _ w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh);
            destruct (B7c eq_refl w Hw) as (h1 & L1 & P1); exists h1; rewrite K by exact HHD; auto |].
    split; [intros _ w Hw; rewrite PTree.gss in Hw; injection Hw as <-; exists h;
            rewrite (Mem.load_store_same _ _ _ _ _ _ Hst); split; [reflexivity | right; exact Hh] |].
    split; [intros E; discriminate E |].
    split; [intros _ w Hw; rewrite PTree.gss in Hw; injection Hw as <-;
            destruct (HitS_ptr _ _ Hh) as (bb & oo & ->); discriminate |].
    split; [intros Hc; rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact (CVt Hc) |].
    split; [intros Hc w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros Hp f Hf; apply (PF1 Hp); rewrite <- (K _ _ _ HpD); exact Hf |].
    intros E; discriminate E.
Qed.

(* call + take: ceil := the static list's result *)
Lemma CP_take_c : forall tk tres cc ty R, ~ In tk trk ->
    trh ge e (CP true false true 1)
      (Ssequence
        (Scall (Some tk)
           (Evar surface_collision._find_ceil_from_list
              (Tfunction [tptr SN; tint; tint; tint; tptr tfloat] tres cc))
           [Etempvar surface_collision._surfaceList (tptr SN);
            Etempvar surface_collision._x tshort; Etempvar surface_collision._y tshort;
            Etempvar surface_collision._z tshort;
            Eaddrof (Evar surface_collision._height tfloat) (tptr tfloat)])
        (Sset surface_collision._ceil (Etempvar tk ty)))
      (CP true false false 1) R.
Proof.
  intros tk tres cc ty R Ntk le M t le' M' out HI H.
  inv H; [| match goal with H1 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
             destruct (CP_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) HI H1)
               as (E & _); contradiction end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ =>
    destruct (CP_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) HI H1)
      as (_ & fl & -> & Hr) end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hx : (PTree.set _ _ _) ! tk = Some _ |- _ => rewrite PTree.gss in Hx; injection Hx as <- end.
  left. split; [reflexivity |].
  assert (Ntr : forall i, In i trk -> i <> tk) by (intros i Hi E; subst; contradiction).
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  pose proof (CVt eq_refl) as Cu.
  destruct (B7c eq_refl _ Cu) as (h0 & L0 & [(_ & ->) | Hh0]);
    [| destruct (HitS_ptr _ _ Hh0) as (bb & oo & E); discriminate E].
  destruct Hr as [(-> & ->) | (h & Hst & Hh)].
  - split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact P |].
    split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact X1 |].
    split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact Z1 |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros c w Hc Hw; rewrite PTree.gso in Hw by (destruct Hc as [-> | ->]; cidne);
            rewrite PTree.gso in Hw by (apply Ntr; destruct Hc as [-> | ->]; cinh); eauto |].
    split; [exact MF |].
    split; [intros _ w Hw; rewrite PTree.gss in Hw; injection Hw as <-; exists c20000;
            split; [exact L0 | left; split; [right |]; reflexivity] |].
    split; [intros _ w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros E; discriminate E |].
    split; [intros Hd w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros E; discriminate E |].
    split; [intros _ w Hw; rewrite PTree.gss in Hw; injection Hw as <-; discriminate |].
    split; [exact PF1 | exact PF2].
  - assert (K : forall ch b' z, b' <> bH -> Mem.load ch M' b' z = Mem.load ch M b' z)
      by (intros ch b' z Hb; eapply Mem.load_store_other; [exact Hst | left; exact Hb]).
    split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact P |].
    split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact X1 |].
    split; [rewrite PTree.gso by cidne; rewrite PTree.gso by (apply Ntr; cinh); exact Z1 |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros c w Hc Hw; rewrite PTree.gso in Hw by (destruct Hc as [-> | ->]; cidne);
            rewrite PTree.gso in Hw by (apply Ntr; destruct Hc as [-> | ->]; cinh); eauto |].
    split; [intros ch b' z Nw; rewrite K by (intros ->; apply Nw; left; reflexivity);
            exact (MF _ _ _ Nw) |].
    split; [intros _ w Hw; rewrite PTree.gss in Hw; injection Hw as <-; exists h;
            rewrite (Mem.load_store_same _ _ _ _ _ _ Hst); split; [reflexivity | right; exact Hh] |].
    split; [intros _ w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh);
            destruct (B7d eq_refl w Hw) as (h1 & L1 & P1); exists h1;
            rewrite K by exact (not_eq_sym HHD); auto |].
    split; [intros E; discriminate E |].
    split; [intros Hd w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by (apply Ntr; cinh); eauto |].
    split; [intros E; discriminate E |].
    split; [intros _ w Hw; rewrite PTree.gss in Hw; injection Hw as <-;
            destruct (HitS_ptr _ _ Hh) as (bb & oo & ->); discriminate |].
    split; [intros Hp f Hf; apply (PF1 Hp); rewrite <- (K _ _ _ HpH); exact Hf |].
    intros E; discriminate E.
Qed.

(* if (dynamicHeight < height) { ceil = dynamicCeil; height = dynamicHeight; } *)
Lemma CP_swap : forall ty1 R,
    trh ge e (CP true false false 1)
      (Ssequence (Sset surface_collision._ceil (Etempvar surface_collision._dynamicCeil ty1))
        (Ssequence (Sset surface_collision._t'9 (Evar surface_collision._dynamicHeight tfloat))
           (Sassign (Evar surface_collision._height tfloat) (Etempvar surface_collision._t'9 tfloat))))
      (CP true false false 1) R.
Proof.
  intros ty1 R le M t le' M' out HI H.
  inv H; [| match goal with H1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
             inv H1; contradiction end].
  match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H2; [| match goal with H1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
                inv H1; contradiction end] end.
  repeat match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
  left. split; [reflexivity |].
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_collision._dynamicCeil _) ?v0 |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hd : eval_expr _ _ _ _ (Evar surface_collision._dynamicHeight _) ?w |- _ =>
    pose proof (CeilHeight.ev_var ge bH bD bpf HHD HpH HpD
                  Hgl2 _ _ _ _ _
                  (or_intror (conj eq_refl eq_refl)) Hd) as Lw end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_collision._t'9 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hx : (PTree.set _ _ _) ! surface_collision._t'9 = Some _ |- _ =>
    rewrite PTree.gss in Hx; injection Hx as <- end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar surface_collision._height _) _ _ _ |- _ =>
    destruct (CeilHeight.lv_var ge bH bD bpf HHD HpH HpD
                Hgl2 _ _ _ bH _ _ _ _
                (or_introl (conj eq_refl eq_refl)) Hl) as (-> & -> & ->) end.
  destruct HI as (P & X1 & Z1 & X2 & Z2 & SL & CE & MF & B7c & B7d & DVt & DVf & CVt & CVf & PF1 & PF2).
  match goal with Hx : le ! surface_collision._dynamicCeil = Some ?v0 |- _ =>
    rename Hx into Hd0; destruct (B7d eq_refl _ Hd0) as (hd0 & Ld0 & Pd0);
    pose proof (DVf eq_refl _ Hd0) as Nd0 end.
  rewrite Ld0 in Lw. injection Lw as <-.
  match goal with Hc : sem_cast (Vsingle hd0) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha; cbn in *; try discriminate end.
  match goal with Hm : By_value _ = By_value _ |- _ => inv Hm end.
  cbn [Mem.storev] in *. rewrite Ptrofs.unsigned_zero in *.
  match goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ => rename Hs into Sw end.
  match type of Sw with Mem.store _ ?M0 _ _ _ = Some ?M1 =>
    assert (K : forall ch b' z, b' <> bH -> Mem.load ch M1 b' z = Mem.load ch M0 b' z)
      by (intros ch b' z Hb; eapply Mem.load_store_other; [exact Sw | left; exact Hb]) end.
  cp_kept.
  all: first
    [ solve [intros ch b' z Nw; rewrite K by (intros ->; apply Nw; left; reflexivity); exact (MF _ _ _ Nw)]
    | solve [intros _ w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gss in Hw; injection Hw as <-;
             exists hd0; rewrite (Mem.load_store_same _ _ _ _ _ _ Sw); split; [reflexivity | exact Pd0]]
    | solve [intros _ w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gso in Hw by cidne;
             destruct (B7d eq_refl w Hw) as (h1 & L1 & P1); exists h1; rewrite K by exact (not_eq_sym HHD); auto]
    | solve [intros _ w Hw; rewrite PTree.gso in Hw by cidne; rewrite PTree.gss in Hw; injection Hw as <-;
             exact Nd0]
    | solve [intros Hp f Hf; apply (PF1 Hp); rewrite <- (K _ _ _ HpH); exact Hf] ].
Qed.

Ltac base_id1 A :=
  lazymatch A with
  | Evar ?x _ => x
  | Ebinop _ ?a1 _ _ => base_id1 a1
  | Ederef ?a1 _ => base_id1 a1
  end.

Ltac solve_cp :=
  lazymatch goal with
  | |- trh _ _ _ (Ssequence (Scall _ _ [_; _; _; _; Eaddrof (Evar surface_collision._dynamicHeight _) _])
                   (Sset _ _)) _ _ =>
      apply CP_take_d; cnin
  | |- trh _ _ _ (Ssequence (Scall _ _ [_; _; _; _; Eaddrof (Evar surface_collision._height _) _])
                   (Sset _ _)) _ _ =>
      apply CP_take_c; cnin
  | |- trh _ _ _ (Ssequence (Sset ?tk (Evar surface_collision._height _)) (Sreturn _)) _ _ =>
      apply CP_ret; first [left; split; reflexivity | right; reflexivity]
  | |- trh _ _ _ (Ssequence (Sset surface_collision._ceil (Etempvar surface_collision._dynamicCeil _)) _) _ _ =>
      apply CP_swap
  | |- trh _ _ _ (Ssequence _ _) _ _ => eapply trh_seq; [solve_cp | solve_cp]
  | |- trh _ _ _ (Sifthenelse _ _ _) _ _ => eapply trh_ite; [solve_cp | solve_cp]
  | |- trh _ _ _ Sskip _ _ => apply trh_skip
  | |- trh _ _ _ (Sset surface_collision._x _) _ _ => apply CP_set_x
  | |- trh _ _ _ (Sset surface_collision._z _) _ _ => apply CP_set_z
  | |- trh _ _ _ (Sset surface_collision._cellX _) _ _ => apply CP_set_cell; left; reflexivity
  | |- trh _ _ _ (Sset surface_collision._cellZ _) _ _ => apply CP_set_cell; right; reflexivity
  | |- trh _ _ _ (Sset surface_collision._surfaceList (Efield (Ederef ?A _) _ _)) _ _ =>
      let pid := base_id1 A in apply (CP_set_sl _ _ _ _ pid); cinh
  | |- trh _ _ _ (Sset _ _) _ _ => apply CP_set_other; cnin
  | |- trh _ _ _ (Sassign (Ederef _ _) (Ecast _ _)) _ _ => apply CP_pf_null
  | |- trh _ _ _ (Sassign (Ederef _ _) (Etempvar _ _)) _ _ => apply CP_pf_ceil
  | |- trh _ _ _ (Sassign (Efield _ _ _) _) _ _ => apply CP_ncalls
  end.

Lemma fc_body_cp :
  trh ge e (CP false true true 0) (fn_body surface_collision.f_find_ceil) (CP true false false 2) RC.
Proof.
  cbn [fn_body surface_collision.f_find_ceil].
  eapply trh_seq; [apply CP_init_h |].
  eapply trh_seq; [apply CP_init_d |].
  solve_cp.
Qed.
End CF.

(* THE PAIRING: the ceiling find_ceil stores into *pceil is NULL, and then
   it returns 20000, or a surface on a CEILING list of the entry memory whose
   hit at the s16 casts of posX / posZ is exactly the returned height --
   for a *pceil outside the lists, gNumCalls and the partitions. *)
Theorem fc_pair : forall (ge : genv), cenv_has ge -> fcl_pinned ge ->
    forall m xv yv zv bpf opf t m' vres,
      Mem.valid_block m bpf ->
      (forall b, Genv.find_symbol ge surface_collision._gNumCalls = Some b ->
         Mem.valid_block m b /\ b <> bpf) ->
      (forall id bp, In id part_ids -> Genv.find_symbol ge id = Some bp ->
         Mem.valid_block m bp /\ ~ is_static_c ge bp /\ bp <> bpf) ->
      (forall hd, part_head ge m hd -> wf_list m (fun b => is_static_c ge b \/ b = bpf) hd) ->
      (forall hd s, part_head ge m hd -> on_list m hd s ->
         exists b o, s = Vptr b o /\ Mem.valid_block m b /\ ~ is_static_c ge b /\ b <> bpf) ->
      eval_funcall function_entry2 ge m (Internal surface_collision.f_find_ceil)
        [xv; yv; zv; Vptr bpf opf] t m' vres ->
      exists h, vres = Vsingle h
        /\ forall f, Mem.loadv Mint32 m' (Vptr bpf opf) = Some f ->
             (f = Vint Int.zero /\ h = c20000)
             \/ exists hd, ceil_head ge m hd /\ on_list m hd f
                  /\ fcl_hit16 m f (ycast xv) (ycast zv) h.
Proof.
  intros ge HC Hcpin m xv yv zv bpf opf t m' vres Hpv Hsv Hpt Hwfm Hsm H.
  inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [surface_collision.f_find_ceil fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with
  | A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ =>
      rename b1 into bH, b2 into bD, A1 into HA1, A2 into HA2, M1 into mA, M2 into mB
  end.
  assert (HnvH : ~ Mem.valid_block m bH) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA1).
  assert (HnvD : ~ Mem.valid_block m bD)
    by (intro HH; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_block_alloc _ _ _ _ _ HA1 _ HH))).
  assert (HHD : bH <> bD)
    by (intros E; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_new_block _ _ _ _ _ HA1))).
  assert (Vne : forall b, Mem.valid_block m b -> b <> bH /\ b <> bD)
    by (intros b Hb; split; intros ->; contradiction).
  assert (LU : forall ch b z, Mem.valid_block m b -> Mem.load ch mB b z = Mem.load ch m b z).
  { intros ch b z Hb.
    rewrite (Mem.load_alloc_unchanged _ _ _ _ _ HA2 _ _ _ (Mem.valid_block_alloc _ _ _ _ _ HA1 _ Hb)).
    exact (Mem.load_alloc_unchanged _ _ _ _ _ HA1 _ _ _ Hb). }
  destruct (Vne _ Hpv) as (HpH & HpD).
  assert (Hgl : forall b, Genv.find_symbol ge surface_collision._gNumCalls = Some b ->
                  b <> bH /\ b <> bD /\ b <> bpf).
  { intros b Hs. destruct (Hsv b Hs) as (Vb & Nb). destruct (Vne _ Vb) as (N1 & N2). auto. }
  assert (PH : forall hd, part_head ge mB hd <-> part_head ge m hd).
  { intros hd; split; intros (id & bp & o & Hin & Hs & Hl); exists id, bp, o;
      (split; [exact Hin | split; [exact Hs |]]); cbn [Mem.loadv] in *;
      destruct (Hpt id bp Hin Hs) as (Vb & _);
      [rewrite <- (LU _ _ _ Vb) | rewrite (LU _ _ _ Vb)]; exact Hl. }
  assert (WFm : forall hd, part_head ge m hd ->
                  wf_list m (fun b => is_static_c ge b \/ b = bpf \/ ~ Mem.valid_block m b) hd).
  { intros hd P. eapply wf_weaken; [exact (Hwfm hd P) |].
    intros b Vb Na [Hs | [Hb | Hn]]; [apply Na; left; exact Hs | apply Na; right; exact Hb | exact (Hn Vb)]. }
  assert (OLm : forall hd s, part_head ge m hd -> on_list mB hd s -> on_list m hd s).
  { intros hd s P OL. eapply ol_transfer; [exact (WFm hd P) | | exact OL].
    intros b z Nw. apply LU. destruct (Coqlib.plt b (Mem.nextblock m)) as [V | V]; [exact V |].
    exfalso. apply Nw. right; right. exact V. }
  assert (CHm : forall hd, ceil_head ge mB hd -> ceil_head ge m hd).
  { intros hd (id & bp & z & x & Hin & Hs & Rz & Rx & Hl); exists id, bp, z, x;
      do 4 (split; [assumption |]); cbn [Mem.loadv] in *;
      destruct (Hpt id bp Hin Hs) as (Vb & _); rewrite <- (LU _ _ _ Vb); exact Hl. }
  assert (HitS_back : forall s h, HitS ge mB xv zv s h ->
            exists hd, ceil_head ge m hd /\ on_list m hd s /\ fcl_hit16 m s (ycast xv) (ycast zv) h).
  { intros s h (hd & F & OL & Ht).
    apply CHm in F. pose proof (ceil_head_part _ _ _ F) as P.
    pose proof (OLm _ _ P OL) as OL'.
    destruct (Hsm _ _ P OL') as (b & o & -> & Vb & _ & _).
    exists hd. split; [exact F | split; [exact OL' |]].
    exact (fcl_hit_transfer mB m b o _ _ h (fun ch z' => LU ch b z' Vb) Ht). }
  set (Wc0 := fun b => b = bH \/ b = bD \/ b = bpf \/ is_static_c ge b).
  assert (Hpart : forall id bp, In id part_ids -> Genv.find_symbol ge id = Some bp -> ~ Wc ge bH bD bpf bp).
  { intros id bp Hin Hs. destruct (Hpt id bp Hin Hs) as (Vb & Ns & Np).
    destruct (Vne _ Vb) as (N1 & N2).
    intros [E | [E | [E | E]]]; [exact (N1 E) | exact (N2 E) | exact (Np E) | exact (Ns E)]. }
  assert (Hwf : forall hd, part_head ge mB hd -> wf_list mB (Wc ge bH bD bpf) hd).
  { intros hd P. apply PH in P. pose proof (Hwfm hd P) as W.
    clear P. induction W as [| bn on nx Hv Hav Hld W IH]; [constructor |].
    apply wf_cons with nx.
    - exact (Mem.valid_block_alloc _ _ _ _ _ HA2 _ (Mem.valid_block_alloc _ _ _ _ _ HA1 _ Hv)).
    - destruct (Vne _ Hv) as (N1 & N2).
      intros [E | [E | [E | E]]]; [exact (N1 E) | exact (N2 E) | apply Hav; right; exact E
                                    | apply Hav; left; exact E].
    - cbn [Mem.loadv] in *. rewrite (LU _ _ _ Hv). exact Hld.
    - exact IH. }
  assert (Hsurf : forall hd s, part_head ge mB hd -> on_list mB hd s ->
                    exists b o, s = Vptr b o /\ ~ Wc ge bH bD bpf b).
  { intros hd s P OL. apply PH in P. pose proof (OLm _ _ P OL) as OL'.
    destruct (Hsm _ _ P OL') as (b & o & -> & Vb & Ns & Np).
    exists b, o. split; [reflexivity |]. destruct (Vne _ Vb) as (N1 & N2).
    intros [E | [E | [E | E]]]; [exact (N1 E) | exact (N2 E) | exact (Np E) | exact (Ns E)]. }
  match goal with Hb : bind_parameter_temps _ _ _ = Some ?L |- _ =>
    assert (HI : CP ge bH bD bpf opf mB xv zv false true true 0 L mB);
    [cbn [bind_parameter_temps surface_collision.f_find_ceil fn_params] in Hb; injection Hb as <- |]
  end.
  { split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [intros w Hw; cbv in Hw; injection Hw as <-; left; reflexivity |].
    split; [intros w Hw; cbv in Hw; injection Hw as <-; left; reflexivity |].
    split; [intros w Hw; cbv in Hw; injection Hw as <-; left; reflexivity |].
    split; [intros c w Hc Hw; destruct Hc as [-> | ->]; cbv in Hw; injection Hw as <-; left; reflexivity |].
    split; [intros; reflexivity |].
    split; [intros E; discriminate E |]. split; [intros E; discriminate E |].
    split; [intros _; reflexivity |]. split; [intros E; discriminate E |].
    split; [intros _; reflexivity |]. split; [intros E; discriminate E |].
    split; intros E; discriminate E. }
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct (fc_body_cp ge bH bD bpf opf mB xv zv HC Hcpin HHD HpH HpD Hgl Hpart Hwf Hsurf
                _ _ _ _ _ _ HI Hx) as [(-> & _) | (_ & HR)] end.
  { match goal with Ho : outcome_result_value _ _ _ _ |- _ => cbn in Ho; contradiction end. }
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [fn_return surface_collision.f_find_ceil] in Ho; rename Ho into HO end.
  destruct out as [| | | [[v ty]|]]; cbn in HO; try contradiction.
  destruct HO as (_ & Hc).
  destruct (HR v ty eq_refl) as (-> & HF).
  destruct v; cbn in Hc; try discriminate Hc. injection Hc as <-.
  exists f. split; [reflexivity |].
  assert (NpH : bpf <> bH) by exact HpH. assert (NpD : bpf <> bD) by exact HpD.
  match goal with Hf : Mem.free_list ?M _ = Some ?R |- _ =>
    first [ change (Mem.free_list M [(bH, 0, 4); (bD, 0, 4)] = Some R) in Hf
          | change (Mem.free_list M [(bD, 0, 4); (bH, 0, 4)] = Some R) in Hf ];
    cbn [Mem.free_list] in Hf; rename M into M3 end.
  match goal with Hf : (match Mem.free ?M ?b1 0 4 with Some _ => _ | None => _ end) = Some _ |- _ =>
    destruct (Mem.free M b1 0 4) as [M4|] eqn:F1; [| discriminate Hf] end.
  match goal with Hf : (match Mem.free ?M ?b1 0 4 with Some _ => _ | None => _ end) = Some _ |- _ =>
    destruct (Mem.free M b1 0 4) as [M5|] eqn:F2; [| discriminate Hf]; injection Hf as <- end.
  intros fl Hl. cbn [Mem.loadv] in Hl.
  erewrite (Mem.load_free _ _ _ _ _ F2) in Hl by (left; congruence).
  erewrite (Mem.load_free _ _ _ _ _ F1) in Hl by (left; congruence).
  destruct (HF fl Hl) as (h' & Eh & Nf & Ph). injection Eh as <-.
  destruct Ph as [([E | E] & Eh) | Hh]; [contradiction | left; auto | right].
  exact (HitS_back _ _ Hh).
Qed.
