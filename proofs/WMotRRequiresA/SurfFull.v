(* ======================================================================= *)
(* SurfFull.v -- everything read_surface_data stores that a wall test reads. *)
(*   tri        slot a holds the triangle t: its nine coordinates, the three *)
(*              normal words as the code rounds them (WallProj.nrm), the     *)
(*              height range (least y - 5, greatest y + 5), the flags byte   *)
(*   read_full  read_surface_data returns NULL or fills a slot with the tri  *)
(*              of its three vertices (SurfRead.read_run tracks only x, z    *)
(*              and a zero normal y)                                         *)
(* The proof is read_run's, with nothing forgotten.                          *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLists SurfLeaves SurfAdd SurfXf SurfVerts SurfTov SurfNy SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
From SM64.Proofs.WMotRRequiresA Require Import WallProj.
Import ListNotations.
Local Open Scope Z_scope.

Record vx : Type := VX { tx1 : Z; ty1 : Z; tz1 : Z; tx2 : Z; ty2 : Z; tz2 : Z; tx3 : Z; ty3 : Z; tz3 : Z }.
Definition ka (t : vx) : Z := (ty2 t - ty1 t) * (tz3 t - tz2 t) - (tz2 t - tz1 t) * (ty3 t - ty2 t).
Definition kb (t : vx) : Z := (tz2 t - tz1 t) * (tx3 t - tx2 t) - (tx2 t - tx1 t) * (tz3 t - tz2 t).
Definition kc (t : vx) : Z := (tx2 t - tx1 t) * (ty3 t - ty2 t) - (ty2 t - ty1 t) * (tx3 t - tx2 t).
Definition nmx (t : vx) : float32 := nrm (ka t) (kb t) (kc t) (ka t).
Definition nmy (t : vx) : float32 := nrm (ka t) (kb t) (kc t) (kb t).
Definition nmz (t : vx) : float32 := nrm (ka t) (kb t) (kc t) (kc t).
Definition big (t : vx) : Prop := Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq (ka t) (kb t) (kc t)))) dtiny = false.
(* originOffset as read_surface_data computes it *)
Definition orig (x y z : Z) (nx ny nz : float32) : float32 :=
  Float32.neg (Float32.add (Float32.add (Float32.mul nx (si x)) (Float32.mul ny (si y))) (Float32.mul nz (si z))).
(* its nine coordinates are near the object's position c *)
Definition nears (c : Z -> Z) (t : vx) : Prop := (near c 0 (tx1 t) /\ near c 1 (ty1 t) /\ near c 2 (tz1 t))
  /\ (near c 0 (tx2 t) /\ near c 1 (ty2 t) /\ near c 2 (tz2 t)) /\ (near c 0 (tx3 t) /\ near c 1 (ty3 t) /\ near c 2 (tz3 t)).
Lemma sub_rp : forall a b, Int.sub (Int.repr a) (Int.repr b) = Int.repr (a - b).
Proof. intros. apply Int.eqm_samerepr. apply Int.eqm_sub; apply Int.eqm_sym, Int.eqm_unsigned_repr. Qed.

Section R.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variable P : block.
Variables no so : ptrofs.
Notation S0 := (Ptrofs.unsigned so).
Hypothesis LY : OW.pool_lay no so.
Variables bsp bsa : block.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Hypothesis Fas : is_fn ge SL._alloc_surface SL.f_alloc_surface.
Hypothesis Hsq : forall va m v m', calls ge SL._sqrtf va m v m' -> m' = m.
Hypothesis Hsv : forall x m v m', sqrt_in x = true -> calls ge SL._sqrtf [Vsingle x] m v m' -> v = Vsingle (Float32.sqrt x).

Definition wd (m : mem) (a d z : Z) : Prop := Mem.load Mint16signed m P (S0 + 48 * a + d) = Some (Vint (Int.repr z)).
Record tri (m : mem) (a : Z) (t : vx) (f : val) : Prop := {
  t_x1 : wd m a 10 (tx1 t); t_y1 : wd m a 12 (ty1 t); t_z1 : wd m a 14 (tz1 t);
  t_x2 : wd m a 16 (tx2 t); t_y2 : wd m a 18 (ty2 t); t_z2 : wd m a 20 (tz2 t);
  t_x3 : wd m a 22 (tx3 t); t_y3 : wd m a 24 (ty3 t); t_z3 : wd m a 26 (tz3 t);
  t_nx : Mem.load Mfloat32 m P (S0 + 48 * a + 28) = Some (Vsingle (nmx t));
  t_ny : Mem.load Mfloat32 m P (S0 + 48 * a + 32) = Some (Vsingle (nmy t));
  t_nz : Mem.load Mfloat32 m P (S0 + 48 * a + 36) = Some (Vsingle (nmz t));
  t_big : big t;
  t_lh : exists l h, wd m a 6 (l - 5) /\ wd m a 8 (h + 5) /\ (l = ty1 t \/ l = ty2 t \/ l = ty3 t) /\ (h = ty1 t \/ h = ty2 t \/ h = ty3 t)
           /\ (l <= ty1 t <= h /\ l <= ty2 t <= h /\ l <= ty3 t <= h);
  t_fl : Mem.load Mint8signed m P (S0 + 48 * a + 4) = Some f;
  t_oo : Mem.load Mfloat32 m P (S0 + 48 * a + 40) = Some (Vsingle (orig (tx1 t) (ty1 t) (tz1 t) (nmx t) (nmy t) (nmz t))) }.
(* vertex i of the buffer V *)
Definition vat (m : mem) (V : block) (i x y z : Z) : Prop := Mem.load Mint16signed m V (6 * i + 2 * 0) = Some (Vint (Int.repr x))
  /\ Mem.load Mint16signed m V (6 * i + 2 * 1) = Some (Vint (Int.repr y)) /\ Mem.load Mint16signed m V (6 * i + 2 * 2) = Some (Vint (Int.repr z)).

Lemma alloc_flags : forall m t m' vr a, 0 <= a < OW.SP_CAP ->
  Mem.load Mint32 m bsp 0 = Some (Vptr P so) -> Mem.load Mint32 m bsa 0 = Some (Vint (Int.repr a)) ->
  eval_funcall function_entry2 ge m (Internal SL.f_alloc_surface) [] t m' vr ->
  Mem.load Mint8signed m' P (S0 + 48 * a + 4) = Some (Vint Int.zero).
Proof.
  intros m t m' vr a Ha L1 L2 H. pose proof (lay no so LY) as Hl. pose proof (Gl _ _ Ssa) as N1. pose proof (Gl _ _ Ssp) as N2. unfold OW.SP_CAP in Ha.
  fstart SL.f_alloc_surface.
  Ltac st2 m1 S := sto m1 S; lazymatch type of S with Mem.store Mint8signed _ _ _ _ = _ => let K := fresh "K8" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K | _ => idtac end.
  repeat auto1. st2 m1 S1. repeat auto1. st2 m2 S2. repeat auto1. st2 m3 S3. repeat auto1. st2 m4 S4.
  repeat auto1. st2 m5 S5. repeat auto1. st2 m6 S6. repeat auto1. unfold Post; evs.
  match goal with K : Mem.load Mint8signed m6 P ?z = Some _ |- _ => replace (S0 + 48 * a + 4) with z by lia; rewrite K; reflexivity end.
Qed.

Theorem read_full : forall m t m' vr V C B d k1 k2 k3 nv c a, 0 <= a < OW.SP_CAP -> 0 <= nv <= 200 ->
  (forall j, 0 <= j < 3 -> -20000 <= c j <= 20000) -> 1 <= c 3 <= 2 -> 0 <= d -> d + 6 <= 4294967295 ->
  0 <= k1 < nv -> 0 <= k2 < nv -> 0 <= k3 < nv ->
  Mem.load Mint32 m C 0 = Some (Vptr B (Ptrofs.repr d)) ->
  Mem.load Mint16signed m B d = Some (Vint (Int.repr k1)) -> Mem.load Mint16signed m B (d + 2) = Some (Vint (Int.repr k2)) ->
  Mem.load Mint16signed m B (d + 4) = Some (Vint (Int.repr k3)) -> verts m V nv c (224 * c 3) ->
  Mem.load Mint32 m bsp 0 = Some (Vptr P so) -> Mem.load Mint32 m bsa 0 = Some (Vint (Int.repr a)) ->
  eval_funcall function_entry2 ge m (Internal SL.f_read_surface_data) [Vptr V (Ptrofs.repr 0); Vptr C (Ptrofs.repr 0)] t m' vr ->
  (vr = Vint (Int.repr 0) /\ m' = m)
  \/ (vr = Vptr P (Ptrofs.repr (S0 + 48 * a)) /\ Mem.load Mint32 m' bsa 0 = Some (Vint (Int.repr (a + 1)))
      /\ exists t, vat m V k1 (tx1 t) (ty1 t) (tz1 t) /\ vat m V k2 (tx2 t) (ty2 t) (tz2 t) /\ vat m V k3 (tx3 t) (ty3 t) (tz3 t)
        /\ nears c t /\ tri m' a t (Vint Int.zero)).
Proof.
  intros m t m' vr V C B d k1 k2 k3 nv c a Ha Hnv Hc Hr Hd1 Hd2 Hk1 Hk2 Hk3 LC L1 L2 L3 VT Lsp Lsa H.
  pose proof (lay no so LY) as Hl. unfold OW.SP_CAP in Ha.
  pose proof (Hc 0 ltac:(lia)) as C0. pose proof (Hc 1 ltac:(lia)) as C1. pose proof (Hc 2 ltac:(lia)) as C2. clear Hc.
  pose proof (VT k1 0 Hk1 ltac:(lia)) as (x1 & X1 & Rx1). pose proof (VT k1 1 Hk1 ltac:(lia)) as (y1 & Y1 & Ry1). pose proof (VT k1 2 Hk1 ltac:(lia)) as (z1 & Z1 & Rz1).
  pose proof (VT k2 0 Hk2 ltac:(lia)) as (x2 & X2 & Rx2). pose proof (VT k2 1 Hk2 ltac:(lia)) as (y2 & Y2 & Ry2). pose proof (VT k2 2 Hk2 ltac:(lia)) as (z2 & Z2 & Rz2).
  pose proof (VT k3 0 Hk3 ltac:(lia)) as (x3 & X3 & Rx3). pose proof (VT k3 1 Hk3 ltac:(lia)) as (y3 & Y3 & Ry3). pose proof (VT k3 2 Hk3 ltac:(lia)) as (z3 & Z3 & Rz3).
  clear VT.
  assert (VA : vat m V k1 x1 y1 z1 /\ vat m V k2 x2 y2 z2 /\ vat m V k3 x3 y3 z3) by exact (conj (conj X1 (conj Y1 Z1)) (conj (conj X2 (conj Y2 Z2)) (conj X3 (conj Y3 Z3)))).
  set (T := VX x1 y1 z1 x2 y2 z2 x3 y3 z3).
  fstart SL.f_read_surface_data.
  Ltac gr := repeat first [ stp | lds | rewrite padd_repr; repeat (rewrite Int.signed_repr by num) | rewrite mul_repr; sx ].
  do 3 (stp; stp; stp; lds; stp; stp; rewrite ?padd_repr; repeat (rewrite Int.signed_repr by num); lds; stp; rewrite mul_repr; sx).
  do 9 (stp; stp; rewrite ?padd_repr; repeat (rewrite Int.signed_repr by num); lds).
  stp; norm na. stp; norm nb. stp; norm nc.
  assert (Ba : B22 na) by (unfold na; apply (cross_22 897); lia). assert (Bb : B22 nb) by (unfold nb; apply (cross_22 897); lia).
  assert (Bc : B22 nc) by (unfold nc; apply (cross_22 897); lia).
  assert (EA : na = ka T) by (unfold na, ka, T; cbn [tx1 ty1 tz1 tx2 ty2 tz2 tx3 ty3 tz3]; ring). assert (EB : nb = kb T) by (unfold nb, kb, T; cbn [tx1 ty1 tz1 tx2 ty2 tz2 tx3 ty3 tz3]; ring).
  assert (EC : nc = kc T) by (unfold nc, kc, T; cbn [tx1 ty1 tz1 tx2 ty2 tz2 tx3 ty3 tz3]; ring).
  clearbody na nb nc. 
  stp. stp. stp. repeat fop. fold (sumsq na nb nc). intros vq m2 EV. 
  pose proof (Hsv _ _ _ _ (sq_arg na nb nc Ba Bb Bc) EV) as ->. apply Hsq in EV. subst m2.
  stp. stp. stp.
  set (KR := [(SL._x1, Vint (Int.repr x1)); (SL._y1, Vint (Int.repr y1)); (SL._z1, Vint (Int.repr z1)); (SL._x2, Vint (Int.repr x2)); (SL._y2, Vint (Int.repr y2));
    (SL._z2, Vint (Int.repr z2)); (SL._x3, Vint (Int.repr x3)); (SL._y3, Vint (Int.repr y3)); (SL._z3, Vint (Int.repr z3));
    (SL._nx, Vsingle (si na)); (SL._ny, Vsingle (si nb)); (SL._nz, Vsingle (si nc)); (SL._mag, Vsingle (Float32.sqrt (sumsq na nb nc)))]).
  clear X1 X2 X3 Y1 Y2 Y3 Z1 Z2 Z3 L1 L2 L3 LC.
  Ltac yty := stp; rewrite ?lt_repr by lia; match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end; cbn [negb]; stp; try stp.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ exists l, (l = y1 \/ l = y2) /\ l <= y1 /\ l <= y2 /\ lsub (KR ++ [ (SL._minY, Vint (Int.repr l)) ]) L).
  { yty; (split; [ reflexivity | split; [ reflexivity | ] ]); [ exists y2 | exists y1 ]; (split; [ lia | split; [ lia | split; [ lia | unfold KR; cbn [app]; known ] ] ]). }
  intros ? L ? (-> & -> & l0 & Rl & U1 & U2 & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KR; cbn [app].
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ exists l, (l = y1 \/ l = y2 \/ l = y3) /\ l <= y1 /\ l <= y2 /\ l <= y3 /\ lsub (KR ++ [ (SL._minY, Vint (Int.repr l)) ]) L).
  { yty; (split; [ reflexivity | split; [ reflexivity | ] ]); [ exists y3 | exists l0 ]; (split; [ lia | split; [ lia | split; [ lia | split; [ lia | unfold KR; cbn [app]; known ] ] ] ]). }
  clear Rl U1 U2 l0. intros ? L ? (-> & -> & l0 & Rl & U1 & U2 & U3 & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KR; cbn [app].
  stp. stp.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ exists h, (h = y1 \/ h = y2) /\ y1 <= h /\ y2 <= h /\ lsub (KR ++ [ (SL._minY, Vint (Int.repr l0)); (SL._maxY, Vint (Int.repr h)) ]) L).
  { yty; (split; [ reflexivity | split; [ reflexivity | ] ]); [ exists y2 | exists y1 ]; (split; [ lia | split; [ lia | split; [ lia | unfold KR; cbn [app]; known ] ] ]). }
  intros ? L ? (-> & -> & h0 & Rh & W1 & W2 & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KR; cbn [app].
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ exists h, (h = y1 \/ h = y2 \/ h = y3) /\ y1 <= h /\ y2 <= h /\ y3 <= h /\ lsub (KR ++ [ (SL._minY, Vint (Int.repr l0)); (SL._maxY, Vint (Int.repr h)) ]) L).
  { yty; (split; [ reflexivity | split; [ reflexivity | ] ]); [ exists y3 | exists h0 ]; (split; [ lia | split; [ lia | split; [ lia | split; [ lia | unfold KR; cbn [app]; known ] ] ] ]). }
  clear Rh W1 W2 h0. intros ? L ? (-> & -> & h0 & Rh & W1 & W2 & W3 & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KR; cbn [app].
  stp. stp. intros vb Eb.
  change (Some (Val.of_bool (Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq na nb nc))) dtiny)) = Some vb) in Eb. injection Eb as <-.
  destruct (Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq na nb nc))) dtiny) eqn:CB;
    [ change (Val.of_bool true) with (Vint Int.one) | change (Val.of_bool false) with (Vint Int.zero) ]; evs; stp.
  { unfold Post; evs. left. split; reflexivity. }
  stp. stp. intros v1 E1. change (Some (Vfloat (Float.div done (Float.of_single (Float32.sqrt (sumsq na nb nc))))) = Some v1) in E1. injection E1 as <-. evs.
  intros v1 E1. change (Some (Vsingle (recip (Float32.sqrt (sumsq na nb nc)))) = Some v1) in E1. injection E1 as <-. evs.
  stp. stp. fop. stp. stp. fop. stp. stp. fop.
  repeat match goal with |- context [Float32.mul (si ?n) (recip (Float32.sqrt (sumsq na nb nc)))] => change (Float32.mul (si n) (recip (Float32.sqrt (sumsq na nb nc)))) with (nrm na nb nc n) end.
  assert (BG : big T) by (unfold big; rewrite <- EA, <- EB, <- EC; exact CB).
  assert (N1 : nrm na nb nc na = nmx T) by (unfold nmx; rewrite <- EA, <- EB, <- EC; reflexivity).
  assert (N2 : nrm na nb nc nb = nmy T) by (unfold nmy; rewrite <- EA, <- EB, <- EC; reflexivity).
  assert (N3 : nrm na nb nc nc = nmz T) by (unfold nmz; rewrite <- EA, <- EB, <- EC; reflexivity).
  revert N1 N2 N3. generalize (nrm na nb nc na) as fx, (nrm na nb nc nb) as fy, (nrm na nb nc nc) as fz. intros fx fy fz N1 N2 N3.
  stp. stp. stp.
  callee Fas m2 EV. pose proof (alloc_flags _ _ _ _ _ Ha Lsp Lsa EV) as Lfl. apply (alloc_surface_run ge Hcenv P no so LY bsp bsa Ssp Ssa m _ m2 _ a Ha Lsp Lsa) in EV as (-> & m1 & Q1 & Ch & _).
  pose proof (Gl _ _ Ssa) as Nsa.
  assert (Lsa2 : Mem.load Mint32 m2 bsa 0 = Some (Vint (Int.repr (a + 1)))).
  { rewrite (chain_load (in_srf P so a) Mint32 bsa 0 _ _ ltac:(intros ? ? ? ? (E & _); left; congruence) Ch).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Q1). cbn [Val.load_result]. rewrite add_repr. reflexivity. }
  assert (Hw : 0 <= S0 + 48 * a /\ S0 + 48 * a + 48 <= 4294967295) by lia.
  subst Post. clear Q1 Ch m1 Lsp Lsa. unfold wd in *. clear - Hcenv Nsa Hw Lsa2 Lfl Hr C0 C1 C2 Rx1 Rx2 Rx3 Ry1 Ry2 Ry3 Rz1 Rz2 Rz3 VA BG N1 N2 N3 Rl U1 U2 U3 Rh W1 W2 W3.
  revert Hw Lfl Lsa2. generalize (Vint (Int.repr (a + 1))) as sa1. intros sa1 Hw Lfl Lsa2.
  Ltac gw := repeat first [ stp | rewrite padd_repr; repeat (rewrite Int.signed_repr by num) | (split; [ reflexivity | ]); evs ].
  Ltac fo2 := lazymatch goal with
    | |- forall v, sem_binary_operation _ Omul (Vsingle ?a) _ (Vint ?b) _ _ = _ -> _ =>
        let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vsingle (Float32.mul a (Float32.of_int b))) = Some v) in E; injection E as <-; evs
    | |- _ => fop end.
  do 9 (gw; stoh). do 3 (gw; fop; stof). gw; repeat fo2; stof. gw; rewrite sub_rp; stoh. gw; rewrite add_repr; stoh. gw.
  right. split; [ reflexivity | split; [ kept | ] ]. exists T. destruct VA as (V1 & V2 & V3).
  split; [ exact V1 | split; [ exact V2 | split; [ exact V3 | split; [ exact (conj (conj Rx1 (conj Ry1 Rz1)) (conj (conj Rx2 (conj Ry2 Rz2)) (conj Rx3 (conj Ry3 Rz3)))) | ] ] ] ].
  constructor; unfold wd; cbn [tx1 ty1 tz1 tx2 ty2 tz2 tx3 ty3 tz3]; unfold T; cbn [tx1 ty1 tz1 tx2 ty2 tz2 tx3 ty3 tz3]; fold T; rewrite <- ?N1, <- ?N2, <- ?N3; try kept; try exact BG.
  - exists l0, h0. split; [ kept | split; [ kept | ] ]. split; [ exact Rl | split; [ exact Rh | lia ] ].
Qed.
End R.
