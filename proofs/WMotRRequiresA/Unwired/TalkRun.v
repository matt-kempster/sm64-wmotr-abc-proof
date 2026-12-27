(* ======================================================================= *)
(* TalkRun.v -- push_mario_out_of_object(m, buddy, padding), run for real.   *)
(*   o_fld, o_raw   an object's field, and rawData.asF32[6 + i], from a      *)
(*                  pointer temp                                             *)
(*   push_run       he stays where he is, or is in the strip (`near`); his   *)
(*                  y is kept.  It asks |minDistance| <= 140 and, for the    *)
(*                  buddy's place, 3684 and 4660; nothing of the distance    *)
(* Premises on two leaves, both facts of the link: sqrtf and atan2s leave    *)
(* memory alone (GeoCalls, AirXc).                                          *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision mario interaction.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList CeilList TerrainSound.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import TalkPush.
Import ListNotations.
Module INT := interaction.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Notation F32 := (Binary.is_finite 24 128).

(* ---- 1. an object's fields ---- *)
Lemma raw_ok : fo1 (prog_comp_env INT.prog) INT._Object INT._rawData 136 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma f32_ok : uo1 (prog_comp_env INT.prog) INT.__764 INT._asF32 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rad_ok : fo1 (prog_comp_env INT.prog) INT._Object INT._hitboxRadius 504 = true.
Proof. vm_compute. reflexivity. Qed.
Section OBJ.
Variable ge : genv.
Hypothesis Hci : forall id co, (prog_comp_env INT.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (e : env) (X : ident) (ty0 : type) (Pb : block) (oo : Z).
Hypothesis Ro : 0 <= oo <= 900000.
Notation OB := (Ederef (Etempvar X ty0) (Tstruct INT._Object noattr)).
Lemma o_fld : forall le m f ty b o bf d, fo1 (prog_comp_env INT.prog) INT._Object f d = true -> 0 <= d <= 1000 ->
  le ! X = Some (Vptr Pb (Ptrofs.repr oo)) -> eval_lvalue ge e le m (Efield OB f ty) b o bf -> b = Pb /\ o = Ptrofs.repr (oo + d) /\ bf = Full.
Proof.
  intros le m f ty b o bf d F Rd T H. inv H; [ | match goal with K : typeof _ = _ |- _ => discriminate K end ].
  match goal with K : typeof _ = _ |- _ => cbn [typeof] in K; injection K as <- <- end.
  match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end.
  match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with Q : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Q end ] end.
  match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end; try match goal with K : access_mode _ = _ |- _ => discriminate K end.
  match goal with C : _ ! INT._Object = Some ?co, K : field_offset _ _ _ = OK _ |- _ =>
    pose proof (fo1_lift _ _ _ _ _ co F Hci C) as Fo; clear F; assert (Eo : OK (d, Full) = OK (delta, bf)) by congruence; injection Eo as <- <- end.
  repeat match goal with K : le ! X = Some _ |- _ => rewrite T in K; injection K as <- <- end.
  split; [ reflexivity | split; [ | reflexivity ] ]. unfold Ptrofs.add. rewrite !Ptrofs.unsigned_repr by num. reflexivity.
Qed.
Notation RAW i := (Ederef (Ebinop Oadd (Efield (Efield OB INT._rawData (Tunion INT.__764 noattr)) INT._asF32 (tarray tfloat 80))
  (Ebinop Oadd (Econst_int (Int.repr 6) tint) (Econst_int (Int.repr i) tint) tint) (tptr tfloat)) tfloat).
Lemma o_raw : forall le m i b o bf, 0 <= i <= 2 -> le ! X = Some (Vptr Pb (Ptrofs.repr oo)) ->
  eval_lvalue ge e le m (RAW i) b o bf -> b = Pb /\ o = Ptrofs.repr (oo + (160 + 4 * i)) /\ bf = Full.
Proof.
  intros le m i b o bf Ri T H. assert (Q136 : 0 <= oo + 136 <= Ptrofs.max_unsigned) by num. assert (Ci : i = 0 \/ i = 1 \/ i = 2) by lia. inv H.
  match goal with K : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv K; [ | match goal with Q : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Q end ] end.
  match goal with K : eval_expr _ _ _ _ (Ebinop Oadd (Econst_int _ _) _ _) _ |- _ => inv K; [ | match goal with Q : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Q end ] end.
  repeat match goal with K : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv K; [ | match goal with Q : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Q end ] end.
  match goal with K : sem_binary_operation _ _ (Vint ?a1) _ (Vint ?a2) _ _ = Some ?w |- _ => change (Some (Vint (Int.add a1 a2)) = Some w) in K; injection K as <- end.
  match goal with K : eval_expr _ _ _ _ (Efield _ INT._asF32 _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Efield _ INT._asF32 _) _ _ _ |- _ => inv K end;
    [ match goal with K : typeof _ = _ |- _ => discriminate K end | ].
  match goal with K : typeof _ = _ |- _ => cbn [typeof] in K; injection K as <- <- end.
  match goal with C : _ ! INT.__764 = Some ?co, K : union_field_offset _ _ _ = OK _ |- _ =>
    rewrite (uo1_lift _ _ INT.__764 INT._asF32 co f32_ok Hci C) in K; injection K as <- <- end.
  match goal with K : eval_expr _ _ _ _ (Efield _ INT._rawData _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Efield _ INT._rawData _) _ _ _ |- _ =>
    destruct (o_fld _ _ _ _ _ _ _ 136 raw_ok ltac:(lia) T K) as (-> & -> & ->) end.
  repeat match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end; try match goal with K : access_mode _ = _ |- _ => discriminate K end.
  match goal with K : sem_binary_operation _ _ (Vptr ?pb ?oz) _ (Vint ?iz) _ _ = Some _ |- _ =>
    change (Some (Vptr pb (Ptrofs.add oz (Ptrofs.mul (Ptrofs.repr 4) (ptrofs_of_int Signed iz)))) = Some (Vptr b o)) in K;
    rewrite padd_mul in K; injection K as <- <- end.
  split; [ reflexivity | split; [ | reflexivity ] ]. unfold padd. rewrite add_repr, Int.signed_repr by num.
  change (Ptrofs.repr 0) with Ptrofs.zero. rewrite Ptrofs.add_zero, Ptrofs.unsigned_repr by exact Q136.
  destruct Ci as [-> | [-> | ->]]; apply (f_equal Ptrofs.repr); cbn; lia.
Qed.
Lemma get_o : forall a d (Q : post) x L m, (forall le m b o bf, le ! X = Some (Vptr Pb (Ptrofs.repr oo)) -> eval_lvalue ge e le m a b o bf -> b = Pb /\ o = Ptrofs.repr (oo + d) /\ bf = Full) ->
  match a with Efield _ _ _ | Ederef _ _ => True | _ => False end -> typeof a = tfloat -> 0 <= d <= 1000 ->
  fnd L X = Some (Vptr Pb (Ptrofs.repr oo)) ->
  (forall v, Mem.load Mfloat32 m Pb (oo + d) = Some v -> Q Out_normal (up x v L) m) -> wp ge e (Sset x a) Q L m.
Proof.
  intros a d Q x L m LV Shp AM Rd T H le t le' m' out A Y. inv Y. eexists. split; [ apply agree_up; exact A | ]. apply H.
  match goal with K : eval_expr _ _ _ _ a _ |- _ => inv K; try contradiction end.
  match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (LV _ _ _ _ _ (A _ _ T) K) as (-> & -> & ->) end.
  match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end; match goal with K : access_mode _ = _ |- _ => rewrite AM in K; try discriminate K; injection K as <- end.
  match goal with K : Mem.loadv _ _ _ = _ |- _ => cbn [Mem.loadv] in K; rewrite Ptrofs.unsigned_repr in K by num; exact K end.
Qed.
End OBJ.

(* ---- 2. push_mario_out_of_object ---- *)
Definition f60 : float32 := Float32.of_bits (Int.repr 1114636288).
Lemma pos_ok : fo1 (prog_comp_env mario.prog) mario._MarioState mario._pos 60 = true.
Proof. vm_compute. reflexivity. Qed.
Definition f50b : float32 := Float32.of_bits (Int.repr 1112014848).
Section PUSH.
Variable ge : genv.
Hypothesis HC : cenv_has ge.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hci : forall id co, (prog_comp_env INT.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Rfl : resolves_to ge SC._find_wall_collisions_from_list SC.f_find_wall_collisions_from_list.
Hypothesis Rfw : resolves_to ge SC._find_wall_collisions SC.f_find_wall_collisions.
Hypothesis Rf3 : resolves_to ge INT._f32_find_wall_collision SC.f_f32_find_wall_collision.
Hypothesis Rff : resolves_to ge INT._find_floor SC.f_find_floor.
Hypothesis Hffl : ffl_pinned ge.
Hypothesis Hfcl : fcl_pinned ge.
Hypothesis Rfc : resolves_to ge mario._find_ceil SC.f_find_ceil.
Hypothesis Hnc : exists bn, Genv.find_symbol ge SC._gNumCalls = Some bn.
Hypothesis Hsq : forall va m v m', calls ge INT._sqrtf va m v m' -> m' = m.
Hypothesis Ha2 : forall va m v m', calls ge INT._atan2s va m v m' -> m' = m.
Variables (bm bs pool : block) (oo mo : Z).
Hypothesis Hbs : Genv.find_symbol ge mario._gSineTable = Some bs.
Hypothesis Nst : ~ is_static ge bm.
Hypothesis Roo : 0 <= oo <= 900000.
Hypothesis Rmo : 0 <= mo <= 900000.
Variables (m : mem) (x y z bx bz r1 r2 pad : float32).
Hypothesis WO : world ge bm m.
Hypothesis QU : forall X Z lb, near X Z = true -> quiet ge m X lb Z.
Hypothesis SO : sine_ok ge m.
Hypothesis Lx : Mem.load Mfloat32 m bm 60 = Some (Vsingle x).
Hypothesis Ly : Mem.load Mfloat32 m bm 64 = Some (Vsingle y).
Hypothesis Lz : Mem.load Mfloat32 m bm 68 = Some (Vsingle z).
Hypothesis Lo : Mem.load Mint32 m bm 136 = Some (Vptr pool (Ptrofs.repr mo)).
Hypothesis Lr1 : Mem.load Mfloat32 m pool (oo + 504) = Some (Vsingle r1).
Hypothesis Lr2 : Mem.load Mfloat32 m pool (mo + 504) = Some (Vsingle r2).
Hypothesis Lbx : Mem.load Mfloat32 m pool (oo + 160) = Some (Vsingle bx).
Hypothesis Lbz : Mem.load Mfloat32 m pool (oo + 168) = Some (Vsingle bz).
Hypothesis Bx : feq bx 3684 = true.
Hypothesis Bz : feq bz 4660 = true.
Hypothesis Hy : btw (-8000) 8000 y = true.
Hypothesis Hd : fb 140 (Float32.add (Float32.add r1 r2) pad).
Definition FP : reg := fun b i => b = bm /\ 60 <= i < 72 \/ is_static ge b.
Lemma get_i : forall g f, resolves_to ge g f -> forall b fd, Genv.find_symbol ge g = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
Proof. intros g f R b fd S F. rewrite Genv.find_funct_find_funct_ptr in F. exact (R _ _ S F). Qed.

Ltac al := match goal with
  | |- forall v, sem_binary_operation _ Oadd (Vsingle ?a) _ (Vsingle ?b) _ _ = Some v -> _ =>
      let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vsingle (Float32.add a b)) = Some v) in E; injection E as <-; evs
  | |- forall v, sem_binary_operation _ Omul (Vsingle ?a) _ (Vsingle ?b) _ _ = Some v -> _ =>
      let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vsingle (Float32.mul a b)) = Some v) in E; injection E as <-; evs
  | |- forall v, sem_binary_operation _ Osub (Vsingle ?a) _ (Vsingle ?b) _ _ = Some v -> _ =>
      let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vsingle (Float32.sub a b)) = Some v) in E; injection E as <-; evs end.
Ltac kl K := let v := fresh "v" in let E := fresh "E" in intros v E; let Q := fresh "Q" in pose proof (eq_trans (eq_sym E) K) as Q; clear E; injection Q as ->; evs.
Ltac go f dd K R := eapply get_o with (d := dd); [ exact R | intros ? ? ? ? ? ? ?; eapply (o_fld ge Hci); [ | exact rad_ok | | eassumption | eassumption ]; lia
  | exact I | reflexivity | lia | clo; reflexivity | kl K ].
Ltac gr ii K := eapply get_o with (d := 160 + 4 * ii); [ exact Roo | intros ? ? ? ? ? ? ?; eapply (o_raw ge Hci); [ | | eassumption | eassumption ]; lia
  | exact I | reflexivity | lia | clo; reflexivity | kl K ].

Ltac fcast := let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch type of E with sem_cast (Vsingle ?f) _ _ _ = _ => change (Some (Vsingle f) = Some v) in E end; injection E as <-; evs.
Lemma loc_ev : forall e le mm X t t' b v, e ! X = Some (b, t) -> eval_expr ge e le mm (Eaddrof (Evar X t) t') v -> v = Vptr b (Ptrofs.repr 0).
Proof.
  intros e le mm X t t' b v He H. inv H; [ | match goal with K : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv K end ].
  match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end; change (Ptrofs.repr 0) with Ptrofs.zero; congruence.
Qed.
Lemma pos_ev : forall e le mm v, le ! INT._m = Some (Vptr bm (Ptrofs.repr 0)) ->
  eval_expr ge e le mm (Ebinop Oadd (Efield (Ederef (Etempvar INT._m (tptr (Tstruct INT._MarioState noattr))) (Tstruct INT._MarioState noattr)) INT._pos (tarray tfloat 3))
    (Econst_int (Int.repr 1) tint) (tptr tfloat)) v -> v = Vptr bm (Ptrofs.repr 64).
Proof using Hcm.
  intros e le mm v T H. inv H; [ | match goal with K : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv K end ].
  match goal with K : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv K; [ | match goal with Q : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Q end ] end.
  match goal with K : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => destruct (ms_lv ge Hcm _ bm INT._m _ _ _ _ _ _ _ _ 60 pos_ok T K) as (-> & -> & ->) end.
  match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end; try match goal with K : access_mode _ = _ |- _ => discriminate K end.
  match goal with K : sem_binary_operation _ _ (Vptr ?pb ?oz) _ (Vint ?iz) _ _ = Some ?w |- _ =>
    change (Some (Vptr pb (Ptrofs.add oz (Ptrofs.mul (Ptrofs.repr 4) (ptrofs_of_int Signed iz)))) = Some w) in K; injection K as <- end.
  f_equal.
Qed.
Lemma num_st : forall b i, numcalls ge b i -> is_static ge b.
Proof. intros b i H. unfold numcalls in H. eexists. split; [ | exact H ]. unfold ff_statics. cbn [In]. auto. Qed.
Lemma y_fin : F32 (Float32.add y f60) = true /\ F32 y = true.
Proof using Hy.
  destruct (btw_v (-8000) 8000 y ltac:(lia) ltac:(lia) Hy) as (Fy & Ry). split; [ | exact Fy ].
  exact (proj1 (add_fin (-8000) 8000 60 60 y f60 ltac:(lia) ltac:(lia) (conj Fy Ry) (feq_fin f60 60 ltac:(lia) ltac:(vm_compute; reflexivity)))).
Qed.
(* a local variable of the function *)
Ltac lc := unfold vK; repeat match goal with K : ?e ! ?i = Some _ |- context [?e ! ?i] => rewrite K end; evs; repeat (split; [ reflexivity | ]).
Theorem push_run : forall t m' vr,
  eval_funcall function_entry2 ge m (Internal INT.f_push_mario_out_of_object) [Vptr bm (Ptrofs.repr 0); Vptr pool (Ptrofs.repr oo); Vsingle pad] t m' vr ->
  fr FP m m' /\ Mem.load Mfloat32 m' bm 64 = Some (Vsingle y)
  /\ exists x' z', Mem.load Mfloat32 m' bm 60 = Some (Vsingle x') /\ Mem.load Mfloat32 m' bm 68 = Some (Vsingle z')
     /\ (x' = x /\ z' = z \/ near x' z' = true).
Proof using All.
  intros t m' vr H. fstartv INT.f_push_mario_out_of_object.
  match goal with A1 : Mem.alloc m 0 _ = (?M, ?b), A2 : Mem.alloc ?M 0 _ = (?M2, ?b2), A3 : Mem.alloc ?M2 0 _ = (?M3, ?b3) |- _ =>
    rename b into bf, b2 into bX, b3 into bZ, M into mA, M2 into mB, M3 into m0, A1 into Al1, A2 into Al2, A3 into Al3 end.
  assert (Vm : Mem.valid_block m bm) by exact (load_valid _ _ _ _ _ Lx). assert (Vp : Mem.valid_block m pool) by exact (load_valid _ _ _ _ _ Lbx).
  assert (VA : forall b, Mem.valid_block m b -> Mem.valid_block mA b) by (intros b V; exact (Mem.valid_block_alloc _ _ _ _ _ Al1 _ V)).
  assert (VB : forall b, Mem.valid_block mA b -> Mem.valid_block mB b) by (intros b V; exact (Mem.valid_block_alloc _ _ _ _ _ Al2 _ V)).
  assert (NF : ~ Mem.valid_block m bf) by (eapply Mem.fresh_block_alloc; exact Al1).
  assert (NX : ~ Mem.valid_block m bX) by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ Al2 (VA _ V))).
  assert (NZ : ~ Mem.valid_block m bZ) by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ Al3 (VB _ (VA _ V)))).
  assert (bf <> bX) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ Al2 (Mem.valid_new_block _ _ _ _ _ Al1))).
  assert (bf <> bZ) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ Al3 (VB _ (Mem.valid_new_block _ _ _ _ _ Al1)))).
  assert (bX <> bZ) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ Al3 (Mem.valid_new_block _ _ _ _ _ Al2))).
  assert (bm <> bf /\ bm <> bX /\ bm <> bZ) as (B1 & B2 & B3) by (repeat split; intros ->; contradiction).
  assert (F0 : fr none m m0).
  { apply fr_new. eapply fr_trans; [ eapply fr_alloc; exact Al1 | eapply fr_trans; [ eapply fr_alloc; exact Al2 | eapply fr_alloc; exact Al3 ] ]. }
  assert (LD : forall ch b d w, Mem.load ch m b d = Some w -> Mem.load ch m0 b d = Some w).
  { intros ch b d w L. rewrite (none_ld _ _ _ _ _ F0 (load_valid _ _ _ _ _ L)). exact L. }
  pose proof (LD _ _ _ _ Lx) as Mx. pose proof (LD _ _ _ _ Ly) as My. pose proof (LD _ _ _ _ Lz) as Mz. pose proof (LD _ _ _ _ Lo) as Mo.
  pose proof (LD _ _ _ _ Lr1) as Mr1. pose proof (LD _ _ _ _ Lr2) as Mr2. pose proof (LD _ _ _ _ Lbx) as Mbx. pose proof (LD _ _ _ _ Lbz) as Mbz.
  match goal with |- wp _ ?E _ _ _ _ => set (e := E) end.
  stp. stp. go INT._hitboxRadius 504 Mr1 Roo. stp. fgt ge Hcm bm INT._m 136. kl Mo. stp. go INT._hitboxRadius 504 Mr2 Rmo. stp. al. al.
  stp. stp. fgte ge Hcm bm INT._m 60 0. kl Mx. stp. gr 0 Mbx. stp. al.
  stp. stp. fgte ge Hcm bm INT._m 60 2. kl Mz. stp. gr 2 Mbz. stp. al.
  assert (FIN : forall m1 mf x' z', fr (fun b i => FP b i \/ ~ Mem.valid_block m b) m m1 -> Mem.load Mfloat32 m1 bm 60 = Some (Vsingle x') ->
    Mem.load Mfloat32 m1 bm 64 = Some (Vsingle y) -> Mem.load Mfloat32 m1 bm 68 = Some (Vsingle z') -> (x' = x /\ z' = z \/ near x' z' = true) ->
    Mem.free_list m1 (blocks_of_env ge e) = Some mf ->
    fr FP m mf /\ Mem.load Mfloat32 mf bm 64 = Some (Vsingle y)
    /\ exists x' z', Mem.load Mfloat32 mf bm 60 = Some (Vsingle x') /\ Mem.load Mfloat32 mf bm 68 = Some (Vsingle z') /\ (x' = x /\ z' = z \/ near x' z' = true)).
  { intros m1 mf x' z' F1 K1 K2 K3 N Hf. apply fr_frees in Hf.
    assert (I : forall b, In b (map (fun q => fst (fst q)) (blocks_of_env ge e)) -> b = bf \/ b = bX \/ b = bZ) by (intros b I; inb I; auto).
    assert (Kp : forall d v, Mem.load Mfloat32 m1 bm d = Some v -> Mem.load Mfloat32 mf bm d = Some v).
    { intros d v L. eapply fr_keep; [ exact Hf | exact L | ]. intros i _ J. destruct (I _ J) as [E | [E | E]]; [ exact (B1 E) | exact (B2 E) | exact (B3 E) ]. }
    split; [ | split; [ exact (Kp _ _ K2) | exists x', z'; auto ] ].
    apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact F1 ]; intros ? ? _ K; exact K | ].
    eapply fr_impl; [ | exact Hf ]. intros b i _ J. right. destruct (I _ J) as [-> | [-> | ->]]; assumption. }
  assert (HX : e ! INT._newMarioX = Some (bX, tfloat)) by reflexivity. assert (HZ : e ! INT._newMarioZ = Some (bZ, tfloat)) by reflexivity.
  assert (HF : e ! INT._floor = Some (bf, tptr (Tstruct INT._Surface noattr))) by reflexivity.
  assert (S0 : sine_ok ge m0) by (exact (sine_keep ge none _ _ F0 (fun _ _ _ K => K) SO)).
  assert (He : e ! mario._gSineTable = None) by reflexivity.
  stp. stp. stp. repeat first [ al | fcast ]. intros w m1 C. apply Hsq in C as ->. evs. stp.
  stp. any1. any1.
  2: { stp. unfold Post. evs. intros mf Hf. exact (FIN m0 mf x z ltac:(eapply fr_impl; [ | exact F0 ]; intros ? ? _ []) Mx My Mz (or_introl (conj eq_refl eq_refl)) Hf). }
  stp. stp. any1. any1.
  1: stp; apply wp_seta; intros ?; evs; stp; repeat any1.
  2: stp; stp; repeat first [ al | fcast ]; intros w2 m1 C; apply Ha2 in C as ->; evs; stp; repeat any1.
  all: stp; stp; gr 0 Mbx; stp; eapply (sin_get_e ge bs Hbs e He); [ left; reflexivity | reflexivity | ];
    intros vs1 zs1 E1; destruct (proj1 (proj2 (S0 _ Hbs)) _ _ E1) as (s1 & -> & Fs1); evs; stp; lc; al; al; fcast; intros m1 S1; ofs S1.
  all: assert (Vs : Mem.valid_block m bs) by exact (proj1 (SO _ Hbs)).
  all: assert (T1 : fr (fun b _ => b = bX \/ b = bZ) m0 m1) by (eapply fr_store; [ exact S1 | ]; intros; left; reflexivity).
  all: assert (LL : forall mk, fr (fun b _ => b = bX \/ b = bZ) m0 mk -> forall ch b d w1, Mem.load ch m b d = Some w1 -> Mem.load ch mk b d = Some w1) by
    (intros mk Tk ch b d w1 L; eapply fr_keep; [ exact Tk | exact (LD _ _ _ _ L) | ]; intros i _ [-> | ->]; [ exact (NX (load_valid _ _ _ _ _ L)) | exact (NZ (load_valid _ _ _ _ _ L)) ]).
  all: assert (S1k : sine_ok ge m1) by (eapply sine_keep; [ exact T1 | | exact S0 ]; intros b z2 E [-> | ->]; change (Genv.find_symbol ge mario._gSineTable = Some bX) in E || change (Genv.find_symbol ge mario._gSineTable = Some bZ) in E;
    rewrite Hbs in E; injection E as ->; contradiction).
  all: pose proof (LL _ T1 _ _ _ _ Lbz) as Kbz.
  all: stp; stp; gr 2 Kbz; stp; eapply (sin_get_e ge bs Hbs e He); [ right; eexists; reflexivity | reflexivity | ];
    intros vs2 zs2 E2; destruct (proj1 (proj2 (S1k _ Hbs)) _ _ E2) as (s2 & -> & Fs2); evs; stp; lc; al; al; fcast; intros m2 S2; ofs S2.
  all: assert (T2 : fr (fun b _ => b = bX \/ b = bZ) m0 m2) by (eapply fr_trans; [ exact T1 | ]; eapply fr_store; [ exact S2 | ]; intros; right; reflexivity).
  all: pose proof (push_near bx bz _ s1 s2 Bx Bz Hd Fs1 Fs2) as Nn.
  all: pose proof (Mem.load_store_same _ _ _ _ _ _ S1) as KX0; cbn [Val.load_result] in KX0.
  all: pose proof (Mem.load_store_same _ _ _ _ _ _ S2) as KZ; cbn [Val.load_result] in KZ.
  all: assert (KX : Mem.load Mfloat32 m2 bX 0 = Mem.load Mfloat32 m1 bX 0) by (apply (Mem.load_store_other _ _ _ _ _ _ S2); left; assumption); rewrite KX0 in KX.
  all: pose proof (LL _ T2 _ _ _ _ Ly) as My2.
  all: set (nx := Float32.add bx _) in *; set (nz := Float32.add bz _) in *; clearbody nx nz; clear S1 S2 KX0 E1 E2 Kbz S1k T1.
  all: assert (N2 : fr none m m2) by (apply fr_new; eapply fr_trans; [ eapply fr_impl; [ | exact F0 ]; intros ? ? _ [] | eapply fr_impl; [ | exact T2 ]; intros b i _ [-> | ->]; right; assumption ]).
  all: assert (W2 : fr (fun b _ => W ge bm b) m m2) by (eapply fr_impl; [ | exact N2 ]; intros ? ? _ []).
  all: stp; eapply wp_call_ev; [ reflexivity | ]; intros le3 va Ag Ev vr3 m3 (b3 & fd3 & t3 & Q1 & Q2 & EV);
    rewrite (get_i _ _ Rf3 _ _ Q1 Q2) in EV; clear Q1 Q2.
  all: repeat match goal with K : eval_exprlist _ _ _ _ _ _ _ |- _ => inv K end.
  all: assert (Tm : le3 ! INT._m = Some (Vptr bm (Ptrofs.repr 0))) by (apply Ag; clo; reflexivity).
  all: repeat match goal with
    | K : eval_expr _ _ _ _ (Eaddrof (Evar INT._newMarioX _) _) _ |- _ => apply (loc_ev _ _ _ _ _ _ _ _ HX) in K
    | K : eval_expr _ _ _ _ (Eaddrof (Evar INT._newMarioZ _) _) _ |- _ => apply (loc_ev _ _ _ _ _ _ _ _ HZ) in K
    | K : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => apply (pos_ev _ _ _ _ Tm) in K
    | K : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv K; [ | match goal with Q : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Q end ] end.
  all: repeat match goal with K : ?w = Vptr _ _ |- _ => is_var w; subst w end.
  all: repeat match goal with
    | K : sem_cast (Vptr ?b1 ?o1) _ _ _ = Some ?w |- _ => change (Some (Vptr b1 o1) = Some w) in K; injection K as <-
    | K : sem_cast (Vsingle ?f1) _ _ _ = Some ?w |- _ => change (Some (Vsingle f1) = Some w) in K; injection K as <- end.
  all: assert (St : forall b, is_static ge b -> Mem.valid_block m2 b /\ b <> bX /\ b <> bm /\ b <> bZ /\ b <> bf) by
    (intros b Sb; pose proof (w_st _ _ _ WO _ Sb) as Vb; split; [ exact (fr_valid _ _ _ _ N2 Vb) | repeat split; intros ->; contradiction ]).
  all: assert (Nu : forall bn, Genv.find_symbol ge SC._gNumCalls = Some bn -> is_static ge bn) by (intros bn Sn; exact (num_st bn 0 Sn)).
  all: assert (F33 : fr (fun b i => three bX bm bZ 0 64 0 b i \/ numcalls ge b i) m2 m3 /\ Mem.load Mfloat32 m3 bX 0 = Some (Vsingle nx)
      /\ Mem.load Mfloat32 m3 bm 64 = Some (Vsingle y) /\ Mem.load Mfloat32 m3 bZ 0 = Some (Vsingle nz)).
  1, 3: clear FIN LL Ag; eapply f32_stay3 with (ge := ge) (m := m2) (b := bX) (oy := f60) (r := f50b);
    [ .. | exact EV ]; clear EV; try assumption;
    lazymatch goal with
    | |- lists_ok _ _ => exact (tr_lists ge bm m m2 WO W2)
    | |- grid _ _ => exact (near_grid _ _ Nn)
    | |- clean _ _ _ _ _ _ => exact (quiet_clean ge m2 nx _ _ nz f50b (tr_quiet ge bm m m2 WO W2 _ _ _ (QU _ _ _ Nn)) (cle_refl _ (proj1 y_fin)) (proj1 y_fin) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))
    | |- Float32.cmp _ _ _ = true => vm_compute; reflexivity
    | |- forall bn, _ -> _ => intros bn Sn; destruct (St bn (Nu bn Sn)) as (? & ? & ? & ? & ?); repeat split; assumption
    | |- Mem.load _ _ bm _ = _ => exact My2
    | |- Mem.load _ _ _ _ = _ => assumption
    | |- _ <= _ <= _ => lia
    | |- _ <> _ => congruence
    | |- _ => idtac end; try assumption.
  all: clear EV; destruct F33 as (F3 & X3 & Y3 & Z3).
  all: assert (F3m : fr (fun b i => FP b i \/ ~ Mem.valid_block m b) m m3) by (eapply fr_trans; [ eapply fr_impl; [ | exact N2 ]; intros ? ? _ [] | ];
    eapply fr_impl; [ | exact F3 ]; intros b i _ [[(-> & _) | [(-> & R) | (-> & _)]] | N]; [ right; exact NX | left; left; split; [ reflexivity | lia ] | right; exact NZ | left; right; exact (num_st _ _ N) ]).
  all: assert (W3 : fr (fun b _ => W ge bm b) m m3) by (apply fr_new; eapply fr_impl; [ | exact F3m ]; intros b i _ [[(-> & _) | Sb] | N]; [ left; left; reflexivity | left; right; exact Sb | right; exact N ]).
  all: assert (K3 : forall d v, d = 60 \/ d = 68 -> Mem.load Mfloat32 m bm d = Some v -> Mem.load Mfloat32 m3 bm d = Some v) by
    (intros d vq Hd3 L; eapply fr_keep; [ exact F3 | exact (LL _ T2 _ _ _ _ L) | ]; cbn [size_chunk]; intros i Hi [[(E & _) | [(_ & R) | (E & _)]] | N]; [ exact (B2 E) | lia | exact (B3 E) | exact (Nst (num_st _ _ N)) ]).
  all: pose proof (K3 _ _ (or_introl eq_refl) Lx) as x3; pose proof (K3 _ _ (or_intror eq_refl) Lz) as z3; clear K3.
  all: evs; stp; stp; stp; lc; kl X3; stp; fgte ge Hcm bm INT._m 60 1; kl Y3; stp; stp; lc; kl Z3; stp; lc; repeat fcast.
  all: intros vr4 m4 (b4 & fd4 & t4 & Q1 & Q2 & EV4); rewrite (get_i _ _ Rff _ _ Q1 Q2) in EV4; clear Q1 Q2.
  all: assert (V3 : Mem.valid_block m3 bf) by (apply (fr_valid _ _ _ _ F3); apply (fr_valid _ _ _ _ T2); exact (Mem.valid_block_alloc _ _ _ _ _ Al3 _ (VB _ (Mem.valid_new_block _ _ _ _ _ Al1)))).
  all: assert (F4 : fr (fun b i => rgn bf 0 4 b i \/ is_static ge b) m3 m4) by
    (let P := fresh "P" in pose proof (ff_fr ge HC Hcenv bm Hffl Hfcl Rfc m m3 bf 0 WO W3 NF V3) as P; 
     assert (R0 : 0 <= 0 <= 1000000) by lia; specialize (P R0); specialize (P _ _ _ _ _ _ EV4); exact (proj2 P)).
  all: assert (K4 : forall b d v, b = bm \/ b = bX \/ b = bZ -> Mem.load Mfloat32 m3 b d = Some v -> Mem.load Mfloat32 m4 b d = Some v) by
    (intros b d vq Hb L; eapply fr_keep; [ exact F4 | exact L | ]; intros i _ [(-> & _) | Sb]; [ destruct Hb as [E | [E | E]]; congruence | destruct (St _ Sb) as (_ & U1 & U2 & U3 & _); destruct Hb as [E | [E | E]]; contradiction ]).
  all: assert (F4m : fr (fun b i => FP b i \/ ~ Mem.valid_block m b) m m4) by (eapply fr_trans; [ exact F3m | ]; eapply fr_impl; [ | exact F4 ]; intros b i _ [(-> & _) | Sb]; [ right; exact NF | left; right; exact Sb ]).
  all: pose proof (K4 _ _ _ (or_introl eq_refl) x3) as x4; pose proof (K4 _ _ _ (or_introl eq_refl) Y3) as y4; pose proof (K4 _ _ _ (or_introl eq_refl) z3) as z4;
    pose proof (K4 _ _ _ (or_intror (or_introl eq_refl)) X3) as X4; pose proof (K4 _ _ _ (or_intror (or_intror eq_refl)) Z3) as Z4; clear K4 EV4 x3 z3 X3 Y3 Z3.
  all: evs; stp; stp; lc; intros flv Efl; evs; stp; any1; any1.
  1: { stp. stp. stp. lc. kl X4. fpte ge Hcenv Hcm bm INT._m 60 0. evs. fcast. intros m5 S5. ofs S5.
    assert (Z5 : Mem.load Mfloat32 m5 bZ 0 = Some (Vsingle nz)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ S5) by (left; congruence); exact Z4).
    stp. stp. lc. kl Z5. fpte ge Hcenv Hcm bm INT._m 60 2. evs. fcast. intros m6 S6. ofs S6. unfold Post. evs. intros mf Hf.
    change (Mem.store Mfloat32 m4 bm 60 (Vsingle nx) = Some m5) in S5. change (Mem.store Mfloat32 m5 bm 68 (Vsingle nz) = Some m6) in S6.
    refine (FIN m6 mf nx nz _ _ _ _ (or_intror Nn) Hf).
    - eapply fr_trans; [ exact F4m | eapply fr_trans; [ eapply fr_store; [ exact S5 | ] | eapply fr_store; [ exact S6 | ] ] ];
        cbn [size_chunk]; intros i Hi; left; left; (split; [ reflexivity | lia ]).
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S6) by (right; left; cbn; lia). exact (Mem.load_store_same _ _ _ _ _ _ S5).
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S6) by (right; left; cbn; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ S5) by (right; right; cbn; lia). exact y4.
    - exact (Mem.load_store_same _ _ _ _ _ _ S6). }
  2: { stp. stp. stp. lc. kl X4. fpte ge Hcenv Hcm bm INT._m 60 0. evs. fcast. intros m5 S5. ofs S5.
    assert (Z5 : Mem.load Mfloat32 m5 bZ 0 = Some (Vsingle nz)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ S5) by (left; congruence); exact Z4).
    stp. stp. lc. kl Z5. fpte ge Hcenv Hcm bm INT._m 60 2. evs. fcast. intros m6 S6. ofs S6. unfold Post. evs. intros mf Hf.
    change (Mem.store Mfloat32 m4 bm 60 (Vsingle nx) = Some m5) in S5. change (Mem.store Mfloat32 m5 bm 68 (Vsingle nz) = Some m6) in S6.
    refine (FIN m6 mf nx nz _ _ _ _ (or_intror Nn) Hf).
    - eapply fr_trans; [ exact F4m | eapply fr_trans; [ eapply fr_store; [ exact S5 | ] | eapply fr_store; [ exact S6 | ] ] ];
        cbn [size_chunk]; intros i Hi; left; left; (split; [ reflexivity | lia ]).
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S6) by (right; left; cbn; lia). exact (Mem.load_store_same _ _ _ _ _ _ S5).
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S6) by (right; left; cbn; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ S5) by (right; right; cbn; lia). exact y4.
    - exact (Mem.load_store_same _ _ _ _ _ _ S6). }
  all: stp; unfold Post; evs; intros mf Hf; exact (FIN m4 mf x z F4m x4 y4 z4 (or_introl (conj eq_refl eq_refl)) Hf).
Qed.
End PUSH.
