(* MoveFoot.v -- what object_step's callees write, at any object and any speed (no value of the slot is assumed).            *)
(*   surf_fr   turn_obj_away_from_surface: its two out-cells                                                                 *)
(*   steep_fr  turn_obj_away_from_steep_floor: oMoveAngleYaw; 0 when there is no floor                                       *)
(*   xz_fr     obj_update_pos_vel_xz: oPosX, oPosZ                                                                            *)
(*   wall_fr   obj_find_wall: oPosX, oPosY (with the value it has), oPosZ, oMoveAngleYaw, the wall counter                    *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision obj_behaviors mario math_util memory.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet.
From SM64.Proofs.WMotRRequiresA Require OrientFoot WallMiss BuddyCalls BuddyObj.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module SC := surface_collision.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation R2 := (Binary.B2R 24 128).

Section MOVE.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Notation evf := (eval_funcall function_entry2 ge).
Variables (pool bco : block) (oo : Z).
Hypothesis Hco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Ncp : bco <> pool.
Hypothesis O1 : 0 <= oo.
Hypothesis O2 : oo + 608 <= 4294967295.
Hypothesis Rsf : resolves_to ge OB._turn_obj_away_from_surface OB.f_turn_obj_away_from_surface.
Hypothesis Hat : forall va m v m', calls ge OB._atan2s va m v m' -> m' = m.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))).
Notation Yw := (BuddyObj.Yw pool oo).
Notation Xz := (BuddyObj.Xz pool oo).
Ltac uP := match goal with P := retQ _ _ |- _ => unfold P end; evs.

Theorem surf_fr : forall m a b c d f x ox z oz t m' vr, evf m (Internal OB.f_turn_obj_away_from_surface) [a; b; c; d; f; Vptr x ox; Vptr z oz] t m' vr ->
  fr (fun b _ => b = x \/ b = z) m m'.
Proof.
  intros m a b c d f x ox z oz t m' vr H. fstart OB.f_turn_obj_away_from_surface.
  stp. OrientFoot.asb. intros m1 K1. evs. OrientFoot.asb. intros m2 K2. evs. uP.
  eapply fr_trans; [ eapply fr_impl; [ | exact K1 ] | eapply fr_impl; [ | exact K2 ] ]; intros ? ? _ ->; auto.
Qed.
(* the walk's state: F or fresh blocks written, o still the slot *)
Definition KS (F : reg) (m0 mk : mem) : Prop := fr (fun b i => F b i \/ ~ Mem.valid_block m0 b) m0 mk /\ cur mk.
Lemma ks_step : forall (F F' : reg) m0 mk m', KS F m0 mk -> fr F' mk m' -> (forall b i, F' b i -> (F b i \/ ~ Mem.valid_block m0 b) /\ b <> bco) -> KS F m0 m'.
Proof.
  intros F F' m0 mk m' (A & B) K I. split.
  - eapply fr_trans; [ exact A | ]. eapply fr_impl; [ | exact K ]. intros b i _ X. exact (proj1 (I b i X)).
  - apply (fr_keep _ _ _ _ _ _ _ K B). intros i _ X. exact (proj2 (I _ _ X) eq_refl).
Qed.
Lemma ks_end : forall F m0 mk l mf, KS F m0 mk -> (forall b, In b (map (fun x : block * Z * Z => fst (fst x)) l) -> ~ Mem.valid_block m0 b) -> Mem.free_list mk l = Some mf -> fr F m0 mf.
Proof.
  intros F m0 mk l mf (A & _) N H. apply fr_frees in H. apply fr_new. eapply fr_trans; [ exact A | ]. eapply fr_impl; [ | exact H ].
  intros b i _ X. right. apply N. clear -X. induction l as [| ((b1 & lo) & hi) l IH]; [ exact X | ]. destruct X as [X | X]; [ left; exact X | right; exact (IH X) ].
Qed.
Ltac ksn S := match goal with I0 : KS ?F ?m0 ?mk |- _ => match type of S with fr _ mk ?m' =>
  let Z := fresh "Z" in assert (Z : KS F m0 m') by (refine (ks_step F _ m0 mk m' I0 S _); let X := fresh "X" in intros ? ? X; repeat match type of X with _ \/ _ => destruct X as [X | X] end; subst;
    (split; [ first [ right; assumption | left; auto ] | congruence ])); clear I0 S; rename Z into I0 end end.
(* a store into the slot at oo + a *)
Ltac kst a := let mm := fresh "mm" in let S := fresh "S" in intros mm S; ofs S;
  match goal with I0 : KS ?F ?m0 ?mk |- _ => match type of S with Mem.store _ mk _ ?z _ = _ => replace z with (oo + a) in S by lia;
    let Z := fresh "Z" in assert (Z : KS F m0 mm) by (refine (ks_step F (fun b i => b = pool /\ oo + a <= i < oo + a + 4) m0 mk mm I0 _ _);
      [ apply (fr_store _ _ _ _ _ _ _ S); cbn [size_chunk]; intros i Hi; split; [ reflexivity | lia ]
      | let R := fresh "R" in intros ? ? (-> & R); split; [ left; split; [ reflexivity | lia ] | congruence ] ]); clear I0; rename Z into I0 end end; evs.
Ltac getcur := stp; vk; gl; evs; match goal with I0 : KS _ _ _ |- _ => let L := fresh "L" in pose proof (proj2 I0) as L; ldk; clear L; evs end.
Ltac wk := repeat lazymatch goal with
  | |- wp _ _ (Ssequence _ _) _ _ _ => stp
  | |- wp _ _ (Sset _ (Evar OB._gCurrentObject _)) _ _ _ => getcur
  | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Scall _ (Evar OB._atan2s _) _) _ _ _ => apply wp_call_ev; [ reflexivity | ]; let C := fresh "C" in intros ? ? _ _ ? ? C; apply Hat in C; subst; evs
  | |- wp _ _ Sskip _ _ _ => stp
  | |- wp _ _ _ _ _ _ => fail
  | |- _ => progress evs end.
Ltac callsf := apply wp_call_ev; [ reflexivity | ]; let A := fresh "A" in let Ev := fresh "Ev" in let C := fresh "C" in intros ? ? A Ev ? ? C;
  let b := fresh "b" in let fd := fresh "fd" in let t := fresh "t" in let F1 := fresh "F1" in let F2 := fresh "F2" in destruct C as (b & fd & t & F1 & F2 & C);
  rewrite (OrientFoot.res_f _ _ _ Rsf _ _ F1 F2) in C; clear F1 F2;
  repeat match goal with Y : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Y end;
  repeat match goal with Y : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv Y; [ | match goal with K : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv K end ] end;
  repeat match goal with Y : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Y end;
  repeat match goal with Y : (PTree.set _ _ _) ! _ = _ |- _ => first [ discriminate Y | (vm_compute in Y; first [ discriminate Y | (injection Y as <- _) | (injection Y as <-) ]) ] end;
  repeat match goal with Y : sem_cast (Vptr ?b1 ?o1) _ _ _ = Some ?v2 |- _ => change (Some (Vptr b1 o1) = Some v2) in Y; injection Y as <- end;
  apply surf_fr in C.
Theorem steep_fr : forall m fl h vx vz t m' vr, cur m ->
  evf m (Internal OB.f_turn_obj_away_from_steep_floor) [fl; h; vx; vz] t m' vr -> fr Yw m m' /\ (vr = Vint (Int.repr 0) \/ vr = Vint (Int.repr 1) /\ fl <> Vint Int.zero).
Proof.
  intros m fl h vx vz t m' vr Lc H. fstartv OB.f_turn_obj_away_from_steep_floor.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ => rename b1 into x1; rename b2 into x2; rename A1 into Al1; rename A2 into Al2; rename M2 into mA end.
  assert (N1 : ~ Mem.valid_block m x1) by exact (Mem.fresh_block_alloc _ _ _ _ _ Al1).
  assert (N2 : ~ Mem.valid_block m x2) by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ Al2 (Mem.valid_block_alloc _ _ _ _ _ Al1 _ V))).
  assert (V0 : Mem.valid_block m bco) by exact (load_valid _ _ _ _ _ Lc).
  assert (B1 : x1 <> bco) by (intros ->; exact (N1 V0)). assert (B2 : x2 <> bco) by (intros ->; exact (N2 V0)).
  assert (I0 : KS Yw m mA).
  { assert (F0 : fr none m mA) by (eapply fr_trans; eapply fr_alloc; eassumption). split; [ eapply fr_impl; [ | exact F0 ]; intros ? ? _ [] | rewrite (none_ld _ _ _ _ _ F0 V0); exact Lc ]. }
  assert (Fin : forall mk mf, KS Yw m mk -> Mem.free_list mk (blocks_of_env ge (PTree.set OB._objYawZ (x2, tfloat) (PTree.set OB._objYawX (x1, tfloat) empty_env))) = Some mf -> fr Yw m mf).
  { intros mk mf K Hf. apply (ks_end _ _ _ _ _ K) in Hf; [ exact Hf | ]. intros b I. vm_compute in I. inb I; subst; assumption. }
  clear Al1 Al2 Lc. stp.
  { destruct (Val.eq fl (Vint Int.zero)) as [E | E].
    - subst fl. stp. intros w Ew. change (Some (Vint Int.one) = Some w) in Ew. injection Ew as <-. evs.
      wk. stp. vk. repeat cpos. split; [ reflexivity | ]. apply bop_any. intros w1. apply cst_any. intros w2. kst 200. stp. uP. intros mf Hf. exact (conj (Fin _ _ I0 Hf) (or_introl eq_refl)).
    - apply OrientFoot.if_any.
      + wk. stp. vk. repeat cpos. split; [ reflexivity | ]. apply bop_any. intros w1. apply cst_any. intros w2. kst 200. stp. uP. intros mf Hf. exact (conj (Fin _ _ I0 Hf) (or_introl eq_refl)).
      + stp. wk. apply OrientFoot.if_any; wk; apply OrientFoot.if_any.
        2, 4: wk; stp; evs; uP; intros mf Hf; exact (conj (Fin _ _ I0 Hf) (or_intror (conj eq_refl E))).
        all: wk; callsf; ksn C; wk; stp; vk; repeat cpos; split; [ reflexivity | ]; apply cst_any; intros w2; kst 200; stp; evs; uP; intros mf Hf; exact (conj (Fin _ _ I0 Hf) (or_introl eq_refl)). }
Qed.
Theorem xz_fr : forall m t m' vr, cur m -> evf m (Internal OB.f_obj_update_pos_vel_xz) [] t m' vr -> fr Xz m m'.
Proof.
  intros m t m' vr Lc H. fstart OB.f_obj_update_pos_vel_xz.
  assert (I0 : KS Xz m m) by exact (conj (fr_refl _ _) Lc).
  wk. stp. vk. repeat cpos. split; [ reflexivity | ]. apply bop_any. intros w1. apply cst_any. intros w2. kst 160.
  wk. stp. vk. repeat cpos. split; [ reflexivity | ]. apply bop_any. intros w3. apply cst_any. intros w4. kst 168.
  uP. exact (fr_new _ _ _ (proj1 I0)).
Qed.

(* ---- obj_find_wall ---- *)
Hypothesis HC : cenv_has ge.
Hypothesis Rfw : resolves_to ge SC._find_wall_collisions SC.f_find_wall_collisions.
Notation ncs b := (Genv.find_symbol ge SC._gNumCalls = Some b).
Definition Wr : reg := fun b i => (b = pool /\ (oo + 160 <= i < oo + 172 \/ oo + 200 <= i < oo + 204)) \/ ncs b.
(* find_wall_collisions on a fresh hitbox leaves its y (FloorSame's lists, in the caller) *)
Definition fwc_y (m : mem) : Prop := forall mm bF t m1 vr, fr none m mm -> ~ Mem.valid_block m bF -> Mem.valid_block mm bF ->
  evf mm (Internal SC.f_find_wall_collisions) [Vptr bF Ptrofs.zero] t m1 vr -> fr (fun b i => (b = bF /\ ~ 4 <= i < 8) \/ ncs b) mm m1.
Hypothesis Ncc : ~ ncs bco.
Hypothesis Npc : ~ ncs pool.
Lemma Rfw' : forall b' fd, Genv.find_symbol ge SC._find_wall_collisions = Some b' -> Genv.find_funct ge (Vptr b' Ptrofs.zero) = Some fd -> fd = Internal SC.f_find_wall_collisions.
Proof. intros b' fd S F. cbn [Genv.find_funct] in F. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [ | congruence ]. exact (Rfw b' fd S F). Qed.
Theorem wall_fr : forall m x y z vx vz t m' vr, cur m -> Mem.valid_block m pool -> fwc_y m -> (forall b, ncs b -> Mem.valid_block m b) ->
  evf m (Internal OB.f_obj_find_wall) [x; Vsingle y; z; vx; vz] t m' vr -> fr Wr m m' /\ (Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) -> Mem.load Mfloat32 m' pool (oo + 164) = Some (Vsingle y)).
Proof.
  intros m x y z vx vz t m' vr Lc Vp FW Vn H. fstartv OB.f_obj_find_wall.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2), A3 : Mem.alloc ?M2 0 _ = (?M3, ?b3) |- _ =>
    rename b1 into bF; rename b2 into x1; rename b3 into x2; rename A1 into Al1; rename A2 into Al2; rename A3 into Al3; rename M3 into mA; rename M1 into ma1; rename M2 into ma2 end.
  match goal with |- wp _ ?E _ _ _ _ => set (e := E) end.
  assert (NF : ~ Mem.valid_block m bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ Al1).
  assert (N1 : ~ Mem.valid_block m x1) by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ Al2 (Mem.valid_block_alloc _ _ _ _ _ Al1 _ V))).
  assert (N2 : ~ Mem.valid_block m x2) by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ Al3 (Mem.valid_block_alloc _ _ _ _ _ Al2 _ (Mem.valid_block_alloc _ _ _ _ _ Al1 _ V)))).
  assert (Np : pool <> bF) by (intros ->; exact (NF Vp)).
  assert (E1 : x1 <> bF) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ Al2 (Mem.valid_new_block _ _ _ _ _ Al1))).
  assert (E2 : x2 <> bF) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ Al3 (Mem.valid_block_alloc _ _ _ _ _ Al2 _ (Mem.valid_new_block _ _ _ _ _ Al1)))).
  assert (VF : Mem.valid_block mA bF) by exact (Mem.valid_block_alloc _ _ _ _ _ Al3 _ (Mem.valid_block_alloc _ _ _ _ _ Al2 _ (Mem.valid_new_block _ _ _ _ _ Al1))).
  assert (V0 : Mem.valid_block m bco) by exact (load_valid _ _ _ _ _ Lc). assert (NCb : ~ ncs bF) by (intros Sn; exact (NF (Vn _ Sn))).
  assert (B0 : bF <> bco) by (intros ->; exact (NF V0)). assert (B1 : x1 <> bco) by (intros ->; exact (N1 V0)). assert (B2 : x2 <> bco) by (intros ->; exact (N2 V0)).
  assert (He : e ! OB._hitbox = Some (bF, wcd)) by (unfold e; rewrite !PTree.gso by discriminate; apply PTree.gss).
  assert (F0 : fr none m mA) by (eapply fr_trans; [ eapply fr_alloc; exact Al1 | eapply fr_trans; eapply fr_alloc; eassumption ]).
  assert (I0 : KS none m mA) by (split; [ eapply fr_impl; [ | exact F0 ]; intros ? ? _ [] | rewrite (none_ld _ _ _ _ _ F0 V0); exact Lc ]).
  assert (P0 : Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) -> Mem.load Mfloat32 mA pool (oo + 164) = Some (Vsingle y))
    by (intros L; rewrite (none_ld _ _ _ _ _ F0 (load_valid _ _ _ _ _ L)); exact L).
  clear Al1 Al2 Al3 Lc.
  set (WI := fun mk : mem => KS Wr m mk /\ Mem.valid_block mk bF /\ (Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) -> pool <> bF /\ Mem.load Mfloat32 mk pool (oo + 164) = Some (Vsingle y))).
  assert (J0 : WI mA).
  { split; [ split; [ eapply fr_impl; [ | exact (proj1 I0) ]; intros ? ? _ [[] | X]; right; exact X | exact (proj2 I0) ] | split; [ exact VF | ] ].
    intros L. split; [ intros ->; exact (NF (load_valid _ _ _ _ _ L)) | exact (P0 L) ]. }
  clear I0 P0 VF.
  assert (ST : forall mk m1 F', WI mk -> fr F' mk m1 -> (forall b i, F' b i -> (Wr b i \/ ~ Mem.valid_block m b) /\ b <> bco /\ (b = pool -> b = bF \/ ~ oo + 164 <= i < oo + 168)) -> WI m1).
  { intros mk m1 F' (A & V & B) K X. split; [ apply (ks_step _ _ _ _ _ A K); intros b i Y; split; [ exact (proj1 (X b i Y)) | exact (proj1 (proj2 (X b i Y))) ] | split; [ exact (fr_valid _ _ _ _ K V) | ] ].
    intros L. destruct (B L) as (Nq & L1). split; [ exact Nq | ]. apply (fr_keep _ _ _ _ _ _ _ K L1). cbn [size_chunk]. intros i Hi Y. destruct (proj2 (proj2 (X _ _ Y)) eq_refl) as [E | E]; [ exact (Nq E) | lia ]. }
  assert (HS : forall mk m1 d v, WI mk -> Mem.store Mfloat32 mk bF d v = Some m1 -> WI m1).
  { intros mk m1 d v J S. apply (ST mk m1 (fun b _ => b = bF) J); [ apply (fr_store _ _ _ _ _ _ _ S); intros; reflexivity | ].
    intros b i ->. split; [ right; exact NF | split; [ exact B0 | intros _; left; reflexivity ] ]. }
  assert (HN : forall mk m1 d v, fr none m mk -> Mem.store Mfloat32 mk bF d v = Some m1 -> fr none m m1).
  { intros mk m1 d v F S. apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact F ]; intros ? ? _ [] | ]. apply (fr_store _ _ _ _ _ _ _ S). intros i _. right. exact NF. }
  assert (LS : forall mk m1 d v, Mem.load Mfloat32 mk bF 4 = Some (Vsingle y) -> 8 <= d -> Mem.store Mfloat32 mk bF d v = Some m1 -> Mem.load Mfloat32 m1 bF 4 = Some (Vsingle y)).
  { intros mk m1 d v L Hd S. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | right; left; cbn [size_chunk]; lia ]. }
  Ltac hst He d := eapply (col_asg ge HC Hcenv _ _ _ He _ _ _ _ d); [ reflexivity | lia | reflexivity | evs ];
    lazymatch goal with |- cst _ _ _ _ _ => idtac | |- _ => apply bop_any; intros ? | |- _ => idtac end; apply cst_any; intros ?.
  Ltac gcw := stp; vk; gl; evs; match goal with J0 : ?WI ?mk |- _ => let L := fresh "L" in pose proof (proj2 (proj1 J0)) as L; ldk; clear L; evs end.
  Ltac wkw := repeat lazymatch goal with
    | |- wp _ _ (Ssequence _ _) _ _ _ => stp
    | |- wp _ _ (Sset _ (Evar OB._gCurrentObject _)) _ _ _ => gcw
    | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
    | |- wp _ _ (Scall _ (Evar OB._atan2s _) _) _ _ _ => apply wp_call_ev; [ reflexivity | ]; let C := fresh "C" in intros ? ? _ _ ? ? C; apply Hat in C; subst; evs
    | |- wp _ _ _ _ _ _ => fail
    | |- _ => progress evs end.
  wk. hst He 0. intros m1 S. pose proof (HN _ _ _ _ F0 S) as F1. pose proof (HS _ _ _ _ J0 S) as J1. clear S J0. evs.
  wk. eapply (col_asg ge HC Hcenv _ _ _ He _ _ _ _ 4); [ reflexivity | lia | reflexivity | evs ]. intros w Ew. change (Some (Vsingle y) = Some w) in Ew. injection Ew as <-.
  intros m2 S. pose proof (HN _ _ _ _ F1 S) as F2. pose proof (HS _ _ _ _ J1 S) as J2. assert (L2 : Mem.load Mfloat32 m2 bF 4 = Some (Vsingle y)) by exact (Mem.load_store_same _ _ _ _ _ _ S). clear S J1. evs.
  wkw. hst He 8. intros m3 S. pose proof (HN _ _ _ _ F2 S) as F3. pose proof (HS _ _ _ _ J2 S) as J3. pose proof (LS _ _ 8 _ L2 ltac:(lia) S) as L3. clear S J2 L2. evs.
  wkw. hst He 12. intros m4 S. pose proof (HN _ _ _ _ F3 S) as F4. pose proof (HS _ _ _ _ J3 S) as J4. pose proof (LS _ _ 12 _ L3 ltac:(lia) S) as L4. clear S J3 L3. evs.
  wkw. hst He 16. intros m5 S. pose proof (HN _ _ _ _ F4 S) as F5. pose proof (HS _ _ _ _ J4 S) as J5. pose proof (LS _ _ 16 _ L4 ltac:(lia) S) as L5. clear S J4 L4. evs.
  wkw. stp. evs. unfold vK. rewrite He. evs. callee Rfw' m6 EV. evs.
  assert (F6 : fr (fun b i => (b = bF /\ ~ 4 <= i < 8) \/ ncs b) m5 m6) by (eapply FW; [ exact F5 | exact NF | exact (proj1 (proj2 J5)) | exact EV ]). clear EV.
  assert (J6 : WI m6).
  { apply (ST m5 m6 _ J5 F6). intros b i [(-> & _) | Sn].
    - split; [ right; exact NF | split; [ exact B0 | intros _; left; reflexivity ] ].
    - split; [ left; right; exact Sn | split; [ intros ->; exact (Ncc Sn) | intros ->; destruct (Npc Sn) ] ]. }
  assert (L6 : Mem.load Mfloat32 m6 bF 4 = Some (Vsingle y)).
  { apply (fr_keep _ _ _ _ _ _ _ F6 L5). cbn [size_chunk]. intros i Hi [(_ & Q) | Sn]; [ lia | ]. exact (NCb Sn). }
  clear J5 L5 F0 F1 F2 F3 F4 F5 F6 HS HN LS.
  assert (Fin : forall mk mf, WI mk -> Mem.free_list mk (blocks_of_env ge e) = Some mf ->
    fr Wr m mf /\ (Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) -> Mem.load Mfloat32 mf pool (oo + 164) = Some (Vsingle y))).
  { intros mk mf (K & V & B) Hf. assert (Nb : forall b, In b (map (fun x : block * Z * Z => fst (fst x)) (blocks_of_env ge e)) -> ~ Mem.valid_block m b).
    { intros b I. vm_compute in I. inb I; subst; assumption. }
    split; [ exact (ks_end _ _ _ _ _ K Nb Hf) | ]. intros L. destruct (B L) as (_ & L1). apply fr_frees in Hf. apply (fr_keep _ _ _ _ _ _ _ Hf L1). intros i _ I. exact (Nb _ I (load_valid _ _ _ _ _ L)). }
  assert (SS : forall mk mb a vb, (a = 160 \/ a = 168 \/ a = 200) -> WI mk -> Mem.store Mfloat32 mk pool (oo + a) vb = Some mb -> WI mb).
  { intros mk mb a vb Ha J S. apply (ST mk mb (fun b i => b = pool /\ oo + a <= i < oo + a + 4) J).
    - apply (fr_store _ _ _ _ _ _ _ S). cbn [size_chunk]. intros i Hi. split; [ reflexivity | lia ].
    - intros b i (-> & Hi). split; [ left; left; split; [ reflexivity | lia ] | split; [ congruence | intros _; right; lia ] ]. }
  assert (SI : forall mk mb vb, WI mk -> Mem.store Mint32 mk pool (oo + 200) vb = Some mb -> WI mb).
  { intros mk mb vb J S. apply (ST mk mb (fun b i => b = pool /\ oo + 200 <= i < oo + 200 + 4) J).
    - apply (fr_store _ _ _ _ _ _ _ S). cbn [size_chunk]. intros i Hi. split; [ reflexivity | lia ].
    - intros b i (-> & Hi). split; [ left; left; split; [ reflexivity | lia ] | split; [ congruence | intros _; right; lia ] ]. }
  assert (SY : forall mk mb, WI mk -> Mem.store Mfloat32 mk pool (oo + 164) (Vsingle y) = Some mb -> WI mb).
  { intros mk mb (K & V & B) S.
    assert (F : fr (fun b i => b = pool /\ oo + 164 <= i < oo + 164 + 4) mk mb) by (apply (fr_store _ _ _ _ _ _ _ S); cbn [size_chunk]; intros i Hi; split; [ reflexivity | lia ]).
    split; [ apply (ks_step _ _ _ _ _ K F); intros b i (-> & Hi); split; [ left; left; split; [ reflexivity | lia ] | congruence ] | split; [ exact (fr_valid _ _ _ _ F V) | ] ].
    intros L. split; [ exact (proj1 (B L)) | exact (Mem.load_store_same _ _ _ _ _ _ S) ]. }
  Ltac sat S a := ofs S; match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (oo + a) in S by lia end.
  wkw. apply OrientFoot.if_any.
  2: { wkw. stp. evs. stp. evs. uP. intros mf Hf. exact (Fin _ _ J6 Hf). }
  wkw. stp. vk. repeat cpos. split; [ reflexivity | ]. apply cst_any. intros ? m7 S. sat S 160. pose proof (SS _ _ 160 _ ltac:(auto) J6 S) as J7.
  assert (L7 : Mem.load Mfloat32 m7 bF 4 = Some (Vsingle y)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L6 | left; congruence ]). clear S J6 L6. evs.
  stp. stp. gcw. stp. eapply (col_set ge HC _ _ _ He _ _ _ _ 4); [ reflexivity | lia | reflexivity | ]. intros w Ew. rewrite L7 in Ew. injection Ew as <-. evs.
  stp. vk. repeat cpos. split; [ reflexivity | ]. intros w Ew. change (Some (Vsingle y) = Some w) in Ew. injection Ew as <-. intros m8 S. sat S 164.
  pose proof (SY _ _ J7 S) as J8. clear S J7 L7. evs.
  wkw. stp. vk. repeat cpos. split; [ reflexivity | ]. apply cst_any. intros ? m9 S. sat S 168. pose proof (SS _ _ 168 _ ltac:(auto) J8 S) as J9. clear S J8. evs.
  wkw. subst e. callsf. match type of C with fr _ _ ?mx => rename mx into m10 end. assert (J10 : WI m10) by (apply (ST m9 m10 _ J9 C); intros bb ii [-> | ->]; (split; [ right; assumption | split; [ assumption | intros E; exfalso; rewrite E in *; contradiction ] ])). clear C J9. evs.
  wkw. stp. vk. repeat cpos. split; [ reflexivity | ]. apply cst_any. intros ? m11 S. sat S 200. pose proof (SI _ _ _ J10 S) as J11. clear S J10. evs.
  stp. evs. uP. intros mf Hf. exact (Fin _ _ J11 Hf).
Qed.
End MOVE.
