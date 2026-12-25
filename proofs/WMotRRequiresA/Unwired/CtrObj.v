(* ===================================================================== *)
(* CtrObj (GOAL 2): load_object_surfaces and load_object_collision_model    *)
(* for ANY node counter, floats, position, scale, transform or sine table   *)
(* (2026-12-25; toward ObjStep.ter_ctr_row).                                 *)
(*  surfs_ctr: the surface counter grows by at most nt, the header's count.  *)
(*  load_ctr:  the same for load_object_collision_model; in a time stop the  *)
(*             counter does not move.  box_ctr (12), lid_ctr (2).            *)
(* THE HYPOTHESES (Kc, at the call): cl (CtrCell: the lists are closed; from  *)
(* surf_obj_ok and "the slot's first word holds no pointer", cl_init), the    *)
(* two pool pointers (spool_ok), gCurrentObject = the slot, collisionData =   *)
(* the mesh, the mesh's cells (mesh_ok), and valid blocks for the globals     *)
(* and for the pools' block P.                                               *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers object_list_processor.
From SM64.Proofs.WMotRRequiresA Require WMotRLevel ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLists Unwired.SurfLeaves Unwired.SurfAdd Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts Unwired.SurfTov Unwired.SurfRead Unwired.SurfObj Unwired.SurfLocm Unwired.CtrCell Unwired.CtrTov.
Import ListNotations.
Local Open Scope Z_scope.

Section O.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (P : block) (no so : ptrofs).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp bco : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Sco : Genv.find_symbol ge SL._gCurrentObject = Some bco.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Hypothesis F : fns ge.
Hypothesis Hsq : forall va m v m', calls ge SL._sqrtf va m v m' -> m' = m.
(* the running slot *)
Variables (Ob : block) (oo : Z).
Hypothesis Sob : Genv.find_symbol ge object_list_processor._gObjectPool = Some Ob.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Notation oc := (Ptrofs.repr oo).

Lemma ocu : Ptrofs.unsigned oc = oo.
Proof. apply Ptrofs.unsigned_repr. num. Qed.
Lemma Nob : Ob <> P /\ Ob <> bnp /\ Ob <> bna /\ Ob <> bdp.
Proof.
  split; [ exact (Gl _ _ Sob) | split; [ exact (ne_sym ge _ _ _ _ Sob Snp eq_refl) | split; [ exact (ne_sym ge _ _ _ _ Sob Sna eq_refl) | exact (ne_sym ge _ _ _ _ Sob Sdp eq_refl) ] ] ].
Qed.
Lemma Nob2 : Ob <> bsa /\ Ob <> bsp /\ Ob <> bco.
Proof. split; [ exact (ne_sym ge _ _ _ _ Sob Ssa eq_refl) | split; [ exact (ne_sym ge _ _ _ _ Sob Ssp eq_refl) | exact (ne_sym ge _ _ _ _ Sob Sco eq_refl) ] ]. Qed.

(* the loader's state: a surfaces handed out *)
Record Kc (A : ptrofs -> Prop) (m : mem) (a : Z) : Prop := {
  k_cl : cl P no bdp Ob oc A m;
  k_np : Mem.load Mint32 m bnp 0 = Some (Vptr P no);
  k_sp : Mem.load Mint32 m bsp 0 = Some (Vptr P so);
  k_sa : Mem.load Mint32 m bsa 0 = Some (Vint (Int.repr a));
  k_co : Mem.load Mint32 m bco 0 = Some (Vptr Ob oc);
  k_vP : Mem.valid_block m P;
  k_vd : Mem.valid_block m bdp;
  k_vO : Mem.valid_block m Ob }.

(* a step away from what Kc reads *)
Definition kaway (X : reg) : Prop := forall b z, X b z -> b <> P /\ b <> bdp /\ b <> bnp /\ b <> bsp /\ b <> bsa /\ b <> bco /\ ~ rng Ob oo 4 b z.
Lemma kc_fr : forall A X m m' a, Kc A m a -> fr X m m' -> (forall b z, Mem.valid_block m b -> X b z -> b <> P /\ b <> bdp /\ b <> bnp /\ b <> bsp /\ b <> bsa /\ b <> bco /\ ~ rng Ob oo 4 b z) -> Kc A m' a.
Proof.
  intros A X0 m m' a [C N S G O VP Vd VO] R0 H0.
  set (X := fun b z => X0 b z /\ Mem.valid_block m b).
  assert (R : fr X m m') by (eapply fr_impl; [ | exact R0 ]; intros b z V I; exact (conj I V)).
  assert (H : kaway X) by (intros b z (I & V); exact (H0 b z V I)). clear R0 H0.
  assert (Kp : forall b v, b = bnp \/ b = bsp \/ b = bsa \/ b = bco -> Mem.load Mint32 m b 0 = Some v -> Mem.load Mint32 m' b 0 = Some v).
  { intros b v Hb L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _ I. apply H in I. destruct I as (_ & _ & I1 & I2 & I3 & I4 & _).
    destruct Hb as [E | [E | [E | E]]]; congruence. }
  constructor; try (apply (fr_valid _ _ _ _ R); assumption); try (apply Kp; [ tauto | assumption ]).
  apply (cl_fr P no bdp Ob oc A X m m' C R VP Vd VO).
  - intros z. split; intros I; apply H in I; destruct I as (I1 & I2 & _); congruence.
  - rewrite ocu. intros z Hz I. apply H in I. destruct I as (_ & _ & _ & _ & _ & _ & I). apply I. split; [ reflexivity | exact Hz ].
Qed.
(* what the list code and the surface code write *)
Definition Fs : reg := fun b z => b = P \/ b = bdp \/ b = bna \/ b = bsa \/ rng Ob oo 4 b z.
Lemma kc_step : forall A A' m m' a a', Kc A m a -> fr Fs m m' -> cl P no bdp Ob oc A' m' -> Mem.load Mint32 m' bsa 0 = Some (Vint (Int.repr a')) -> Kc A' m' a'.
Proof.
  intros A A' m m' a a' [C N S G O VP Vd VO] R C' G'. destruct Nob as (_ & N2 & _). destruct Nob2 as (_ & N5 & N6).
  assert (Kp : forall b g v, Genv.find_symbol ge g = Some b -> Pos.eqb g SL._gDynamicSurfacePartition = false -> Pos.eqb g SL._gSurfaceNodesAllocated = false ->
     Pos.eqb g SL._gSurfacesAllocated = false -> Pos.eqb g object_list_processor._gObjectPool = false -> Mem.load Mint32 m b 0 = Some v -> Mem.load Mint32 m' b 0 = Some v).
  { intros b g v Sg E1 E2 E3 E4 L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _ [I | [I | [I | [I | (I & _)]]]]; revert I.
    - exact (Gl _ _ Sg).
    - exact (ne_sym ge _ _ _ _ Sg Sdp E1).
    - exact (ne_sym ge _ _ _ _ Sg Sna E2).
    - exact (ne_sym ge _ _ _ _ Sg Ssa E3).
    - exact (ne_sym ge _ _ _ _ Sg Sob E4). }
  constructor; try (apply (fr_valid _ _ _ _ R); assumption); try assumption.
  - exact (Kp _ _ _ Snp eq_refl eq_refl eq_refl eq_refl N).
  - exact (Kp _ _ _ Ssp eq_refl eq_refl eq_refl eq_refl S).
  - exact (Kp _ _ _ Sco eq_refl eq_refl eq_refl eq_refl O).
Qed.
Definition W (A : ptrofs -> Prop) (m0 m : mem) (a : Z) : Prop := Kc A m a /\ fr Fs m0 m.
Lemma w_store : forall A m0 m a ch z v m', W A m0 m a -> Mem.store ch m P z v = Some m' -> oks P bdp Ob oc A ch P z v -> W A m0 m' a.
Proof.
  intros A m0 m a ch z v m' (K & R) S O.
  assert (R1 : fr Fs m m') by (eapply fr_store; [ exact S | intros i _; left; reflexivity ]).
  split; [ | eapply fr_trans; eassumption ].
  apply (kc_step A A m m' a a K R1); [ exact (cl_store _ _ _ _ _ _ _ _ _ _ _ _ (k_cl _ _ _ K) S O) | ].
  rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact (k_sa _ _ _ K) | left; exact (Gl _ _ Ssa) ].
Qed.
(* a halfword or a byte is no pointer *)
Definition nar (ch : memory_chunk) : bool := match ch with Mint32 | Many32 | Many64 => false | _ => true end.
Lemma w_nar : forall A m0 m a ch z v m', W A m0 m a -> Mem.store ch m P z v = Some m' -> nar ch = true -> W A m0 m' a.
Proof.
  intros A m0 m a ch z v m' H S N. apply (w_store _ _ _ _ _ _ _ _ H S). left.
  split; [ | split ]; intros ->; discriminate N.
Qed.
Lemma w_read : forall A m t m' vr a v1 v2, Kc A m a ->
  eval_funcall function_entry2 ge m (Internal SL.f_read_surface_data) [v1; v2] t m' vr ->
  (vr = Vint (Int.repr 0) /\ m' = m) \/ ((exists q, vr = Vptr P q) /\ W A m m' (a + 1)).
Proof.
  intros A m t m' vr a v1 v2 K H.
  destruct (read_ctr ge Hcenv P no so bnp bna bdp Gl Ob oc Nob bsp bsa Ssp Ssa (proj1 Nob2) (f_surf _ F) Hsq A m t m' vr a v1 v2
    (k_cl _ _ _ K) (k_sp _ _ _ K) (k_sa _ _ _ K) H) as [E | (Q & C & R & L)]; [ left; exact E | right; split; [ exact Q | ] ].
  assert (R1 : fr Fs m m') by (eapply fr_impl; [ | exact R ]; intros b z _ [I | I]; unfold Fs; auto).
  split; [ exact (kc_step A A m m' a (a + 1) K R1 C L) | exact R1 ].
Qed.
Lemma w_add : forall A m0 m t m' vr a q, W A m0 m a ->
  eval_funcall function_entry2 ge m (Internal SL.f_add_surface) [Vptr P q; Vint (Int.repr 1)] t m' vr -> exists A', W A' m0 m' a.
Proof.
  intros A m0 m t m' vr a q (K & R0) H.
  destruct (add_ctr ge Hcenv P no bnp bna bdp Snp Sna Sdp Gl Ob oc Nob (f_node _ F) (f_min _ F) (f_max _ F) (f_low _ F) (f_upp _ F) (f_cell _ F) A m t m' vr q
    (k_cl _ _ _ K) (k_np _ _ _ K) H) as (A' & C & R).
  assert (N : bsa <> P /\ bsa <> bdp /\ bsa <> bna /\ bsa <> Ob).
  { split; [ exact (Gl _ _ Ssa) | split; [ exact (ne_sym ge _ _ _ _ Ssa Sdp eq_refl) | split; [ exact (ne_sym ge _ _ _ _ Ssa Sna eq_refl) | exact (ne_sym ge _ _ _ _ Ssa Sob eq_refl) ] ] ]. }
  destruct N as (N1 & N2 & N3 & N4).
  assert (R1 : fr Fs m m') by (eapply fr_impl; [ | exact R ]; intros b z _ [I | [I | [I | I]]]; unfold Fs; rewrite ?ocu in I; tauto).
  exists A'. split; [ | eapply fr_trans; eassumption ].
  apply (kc_step A A' m m' a a K R1 C). apply (fr_keep _ _ _ _ _ _ _ R (k_sa _ _ _ K)).
  intros i _ [I | [I | [I | (I & _)]]]; congruence.
Qed.

Section S.
Variables (V C B : block).
Hypothesis NCP : C <> P /\ forall g, Genv.find_symbol ge g <> Some C.
Hypothesis NBC : B <> C /\ B <> P /\ B <> bdp /\ B <> bna /\ B <> bsa /\ B <> Ob.

Lemma c_away : forall b z, rng C 0 4 b z -> b <> P /\ b <> bdp /\ b <> bnp /\ b <> bsp /\ b <> bsa /\ b <> bco /\ ~ rng Ob oo 4 b z.
Proof.
  intros b z (-> & _). destruct NCP as (N & G). split; [ exact N | ].
  split; [ intros E; exact (G _ (eq_trans Sdp (f_equal Some (eq_sym E)))) | ]. split; [ intros E; exact (G _ (eq_trans Snp (f_equal Some (eq_sym E)))) | ].
  split; [ intros E; exact (G _ (eq_trans Ssp (f_equal Some (eq_sym E)))) | ]. split; [ intros E; exact (G _ (eq_trans Ssa (f_equal Some (eq_sym E)))) | ].
  split; [ intros E; exact (G _ (eq_trans Sco (f_equal Some (eq_sym E)))) | intros (E & _); exact (G _ (eq_trans Sob (f_equal Some (eq_sym E)))) ].
Qed.
Lemma c_nfs : forall z, ~ Fs C z.
Proof.
  destruct NCP as (N & G). intros z [E | [E | [E | [E | (E & _)]]]]; [ exact (N E) | | | | ]; rewrite E in G;
    [ exact (G _ Sdp) | exact (G _ Sna) | exact (G _ Ssa) | exact (G _ Sob) ].
Qed.
Lemma b_nfs : forall z, ~ Fs B z.
Proof. destruct NBC as (_ & N1 & N2 & N3 & N4 & N5). intros z [E | [E | [E | [E | (E & _)]]]]; congruence. Qed.
Definition Fl : reg := fun b z => Fs b z \/ rng C 0 4 b z.
Lemma fl_s : forall m m', fr Fs m m' -> fr Fl m m'.
Proof. intros m m' H. eapply fr_impl; [ | exact H ]. intros b z _ I. left. exact I. Qed.
Lemma fl_c : forall m m' z v, Mem.store Mint32 m C z v = Some m' -> z = 0 -> fr (rng C 0 4) m m'.
Proof. intros m m' z v S ->. eapply fr_store; [ exact S | intros i Hi; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]. Qed.

Theorem surfs_ctr : forall A m t m' vr a d nt sh, 0 <= nt -> 0 <= d -> d + 2 * (2 + 3 * nt) <= 4294967295 -> nt < 32768 ->
  sh 0 = 0 -> sh 1 = nt -> dat m B d (2 + 3 * nt) sh -> Mem.load Mint32 m C 0 = Some (Vptr B (Ptrofs.repr d)) -> Kc A m a ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_surfaces) [Vptr C (Ptrofs.repr 0); Vptr V (Ptrofs.repr 0)] t m' vr ->
  exists A' a', a <= a' <= a + nt /\ Kc A' m' a' /\ fr Fl m m' /\ Mem.load Mint32 m' C 0 = Some (Vptr B (Ptrofs.repr (d + 4 + 6 * nt))).
Proof.
  intros A m t m' vr a d nt sh H6 Hd1 Hd2 Hnt Sh0 Sh1 DT LC K0 H.
  destruct (DT 0 ltac:(lia)) as (L0 & _). destruct (DT 1 ltac:(lia)) as (L1 & _). rewrite Sh0 in L0. rewrite Sh1 in L1.
  replace (d + 2 * 0) with d in L0 by lia. replace (d + 2 * 1) with (d + 2) in L1 by lia.
  assert (NCB : B <> C) by exact (proj1 NBC). clear DT.
  assert (K0' : unit -> Kc A m a) by (intros _; exact K0). clear K0.
  fstart SL.f_load_object_surfaces.
  stp. stp. stp. lds. stp. lds. stp. stp. stp. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov. rename S into S1.
  stp. stp. stp. lds. stp. lds. stp. stp. stp. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov. rename S into S2.
  stp. stp. stp. sx. callee (f_force _ F) ma EV. apply (force_run ge Hcenv) in EV as (-> & ->). stp. sx.
  stp. stp. stp. sx. callee (f_nocam _ F) ma EV. apply (nocam_run ge Hcenv) in EV as ->. stp. anyv. stp. sany.
  match goal with S2 : Mem.store _ _ _ _ _ = Some ?x |- wp _ _ _ _ _ ?x => rename x into m0 end.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m0 /\
     lsub [ (SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertexData, Vptr V (Ptrofs.repr 0)); (SL._surfaceType, Vint (Int.repr 0));
            (SL._numSurfaces, Vint (Int.repr nt)); (SL._hasForce, Vint (Int.repr 0)) ] L).
  { stp. stp. intros bw _. evs. anyv. callee (f_seg _ F) ma EV. apply (seg_run ge Hcenv) in EV as ->.
    strt. stp. anyl. apply cond_any; stp; sx; (split; [ reflexivity | split; [ reflexivity | known ] ]). }
  intros o Lx mz (-> & -> & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb Lx.
  assert (LC0 : Mem.load Mint32 m0 C 0 = Some (Vptr B (Ptrofs.repr (d + 4)))).
  { match goal with K : Mem.load Mint32 m0 C 0 = Some (Vptr B (Ptrofs.repr ?x)) |- _ => replace (d + 4) with x by lia; exact K end. }
  assert (F0 : fr (rng C 0 4) m m0) by (eapply fr_trans; (eapply fl_c; [ eassumption | reflexivity ])).
  pose proof (kc_fr A _ m m0 a (K0' tt) F0 (fun b z _ => c_away b z)) as K1.
  apply (fr_impl _ Fl) in F0; [ | intros b z _ I; right; exact I ].
  repeat match goal with K : Mem.load _ m0 B _ = _ |- _ => clear K | S : Mem.store _ _ _ _ _ = Some _ |- _ => clear S end. clear K0'.
  stp. stp.
  apply wp_loop with (I := fun L mk => exists k A1 a1, 0 <= k <= nt /\ a <= a1 <= a + k /\ Kc A1 mk a1 /\ fr Fl m mk
     /\ Mem.load Mint32 mk C 0 = Some (Vptr B (Ptrofs.repr (d + 4 + 6 * k))) /\ lsub (KO V C nt k) L).
  { exists 0, A, a. split; [ lia | split; [ lia | split; [ exact K1 | split; [ exact F0 | split; [ replace (d + 4 + 6 * 0) with (d + 4) by lia; exact LC0 | unfold KO; known ] ] ] ] ]. }
  clear LC0 F0 K1. intros Lx mk (k & A1 & a1 & Hk & Ha1 & K1 & F1 & LCk & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb Lx. unfold KO.
  stp. stp. rewrite lt_repr by lia. destruct (Z.ltb_spec k nt) as [Ek | Ek]; cbn [negb]; stp.
  2: { unfold Post; evs. exists A1, a1. replace k with nt in * by lia. exact (conj Ha1 (conj K1 (conj F1 LCk))). }
  stp. stp. stp. callee (f_read _ F) m2 EV. apply (w_read A1 mk _ m2 _ a1 _ _ K1) in EV.
  stp.
  apply wp_mid with (R := fun o L mq => o = Out_normal /\ (exists A2 a2, a1 <= a2 <= a1 + 1 /\ W A2 mk mq a2) /\ lsub (KO V C nt k) L).
  { destruct EV as [(-> & ->) | ((q & ->) & W1)].
    - stp. change (negb (Int.eq (Int.repr 0) (Int.repr 0))) with false. cbn [negb]. stp.
      split; [ reflexivity | split; [ exists A1, a1; split; [ lia | split; [ exact K1 | apply fr_refl ] ] | unfold KO; known ] ].
    - assert (LO2 : Mem.load Mint32 m2 bco 0 = Some (Vptr Ob oc)) by exact (k_co _ _ _ (proj1 W1)).
      assert (Gob : gd P Ob oc A1 (Vptr Ob oc)) by (right; split; reflexivity).
      stp. stp. stp. stp. gl. evs. lds. stp. split; [ reflexivity | ]. evs. intros m3 S.
      pose proof (w_store _ _ _ _ _ _ _ _ W1 S (or_intror (or_introl Gob))) as W2. clear W1 S LO2 Gob.
      (* the other stores: halfwords and bytes *)
      Ltac wst W2 := strt; stp; (split; [ reflexivity | ]); evs; anyl; let m4 := fresh "m" in let S := fresh "S" in intros m4 S;
        let W3 := fresh "W" in pose proof (w_nar _ _ _ _ _ _ _ _ W2 S eq_refl) as W3;
        clear W2 S; rename W3 into W2; evs.
      do 2 (stp; repeat stp; (split; [ reflexivity | ]); evs; anyl; let m4 := fresh "m" in let S := fresh "S" in intros m4 S;
        let W3 := fresh "W" in pose proof (w_nar _ _ _ _ _ _ _ _ W2 S eq_refl) as W3;
        clear W2 S; rename W3 into W2; evs).
      do 2 wst W2.
      stp. callee (f_add _ F) mw EV2. apply (w_add _ _ _ _ _ _ _ _ W2) in EV2 as (A2 & W3).
      split; [ reflexivity | split; [ exists A2, (a1 + 1); split; [ lia | exact W3 ] | unfold KO; known ] ]. }
  clear EV m2 K1.
  intros o Lx mq (-> & (A2 & a2 & Ha2 & K2 & F2) & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb Lx. unfold KO.
  assert (LCq : Mem.load Mint32 mq C 0 = Some (Vptr B (Ptrofs.repr (d + 4 + 6 * k)))).
  { apply (fr_keep _ _ _ _ _ _ _ F2 LCk). intros z _. apply c_nfs. }
  stp. stp. stp. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov. stp. rewrite add_repr.
  match goal with S : Mem.store _ mq C _ _ = Some ?x |- _ => rename x into me; pose proof (fl_c _ _ _ _ S eq_refl) as F7 end.
  exists (k + 1), A2, a2. split; [ lia | split; [ lia | split; [ | split; [ | split ] ] ] ].
  - exact (kc_fr A2 _ mq me a2 K2 F7 (fun b z _ => c_away b z)).
  - eapply fr_trans; [ exact F1 | eapply fr_trans; [ exact (fl_s _ _ F2) | eapply fr_impl; [ | exact F7 ]; intros b z _ I; right; exact I ] ].
  - replace (d + 4 + 6 * (k + 1)) with (d + 4 + 6 * k + 2 * 3) by lia. assumption.
  - unfold KO; known.
Qed.
End S.
End O.
