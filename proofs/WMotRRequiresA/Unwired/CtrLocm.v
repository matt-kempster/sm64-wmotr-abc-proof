(* ===================================================================== *)
(* CtrLocm (GOAL 2): load_object_collision_model moves the surface counter  *)
(* by at most the mesh's triangle count, and not at all in a time stop, for *)
(* ANY node counter, floats, position, scale, transform or sine table       *)
(* (2026-12-25; toward ObjStep.ter_ctr_row).  load_ctr, then box_ctr (12)   *)
(* and lid_ctr (2).  The hypotheses are CtrObj.Kc at the call, the mesh     *)
(* cells, collisionData = the mesh, and "globals are valid blocks".         *)
(* WHERE THEY COME FROM at the native call (box word 8, lid word 10):        *)
(*  globals valid: ObjStep.sym_valid_P.  Pool pointers: spool_ok.  Mesh       *)
(*  cells: ter_ok.  cl: CtrCell.cl_init.  STILL MISSING:                      *)
(*   - collisionData = the mesh: coll_pin allows NULL at any script word; it   *)
(*     must say Vptr mesh 0 for a box / lid whose cursor is past the           *)
(*     LOAD_COLLISION_DATA word;                                              *)
(*   - the pools' block P is valid (no clause found; needed because the        *)
(*     loader's own locals are fresh blocks);                                 *)
(*   - the slot's first word is no pointer, carried from loop_pre to the call. *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers object_list_processor.
From SM64.Proofs.WMotRRequiresA Require WMotRLevel ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLists Unwired.SurfLeaves Unwired.SurfAdd Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts Unwired.SurfTov Unwired.SurfRead Unwired.SurfObj Unwired.SurfLocm Unwired.CtrCell Unwired.CtrTov Unwired.CtrObj.
Import ListNotations.
Local Open Scope Z_scope.

(* block inequalities, folded: lia splits on every one it sees *)
Definition sep (x : block) (l : list block) : Prop := ~ In x l.
Lemma sep_ne : forall x l y, sep x l -> In y l -> x <> y.
Proof. intros x l y H I ->. exact (H I). Qed.
Ltac inx := cbn [In]; tauto.

Section O.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (P : block) (no so : ptrofs).
Variables bnp bsp bna bsa bdp bco : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Sco : Genv.find_symbol ge SL._gCurrentObject = Some bco.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Hypothesis F : fns ge.
Hypothesis F2 : fns2 ge.
Hypothesis Hsq : forall va m v m', calls ge SL._sqrtf va m v m' -> m' = m.
Variables (Ob : block) (oo : Z).
Hypothesis Sob : Genv.find_symbol ge object_list_processor._gObjectPool = Some Ob.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Notation K := (Kc P no so bnp bsp bsa bdp bco Ob oo).
Notation oc := (Ptrofs.repr oo).

Section MESH.
Variables (B : block) (gB : ident) (l : list Z) (nv nt s : Z).
Hypothesis SB : Genv.find_symbol ge gB = Some B.
Hypothesis GB : forallb (fun g => negb (Pos.eqb gB g)) (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr) = true.
Hypothesis Hmb : mesh_b l nv nt s = true.
Hypothesis Hln : 5 + 3 * nv + 3 * nt <= Zlength l <= 1000000.
Hypothesis Hsz : 0 <= nv <= 200 /\ 0 <= nt < 32768.

(* everything the call may write, besides its own locals.  Of the slot: its
   first word (node flags; the list heads too, as the walk is over any node),
   throwMatrix, the draw distance and the transform *)
Definition Fslot : reg := fun b z => b = Ob /\ (oo <= z < oo + 4 \/ oo + 80 <= z < oo + 84 \/ oo + 412 <= z < oo + 416 \/ oo + 540 <= z < oo + 604).
Definition Fall : reg := fun b z => b = P \/ b = bdp \/ b = bna \/ b = bsa \/ Fslot b z.

Theorem load_ctr : forall A m t m' vr a,
  (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b) ->
  K A m a -> Mem.load Mint32 m Ob (oo + 536) = Some (Vptr B (Ptrofs.repr 0)) -> dat m B 0 (Zlength l) (shf l) ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr ->
  fr Fall m m' /\ exists a', a <= a' <= a + (if OW.tsa ge m then 0 else nt) /\ Mem.load Mint32 m' bsa 0 = Some (Vint (Int.repr a')).
Proof.
  intros A m t m' vr a GV K0 LC DT H.
  destruct Hsz as (Hnv & Hnt).
  assert (MB : shf l 1 = nv /\ shf l (2 + 3 * nv) = 0 /\ shf l (3 + 3 * nv) = nt /\ shf l (4 + 3 * nv + 3 * nt) = 65).
  { pose proof Hmb as Q. unfold mesh_b in Q. cbv zeta in Q. repeat rewrite andb_true_iff in Q. destruct Q as (((((K1 & K2) & K3) & K4) & _) & _).
    apply Z.eqb_eq in K1, K2, K3, K4. auto. }
  destruct MB as (M1 & M2 & M3 & M4). revert DT M1 M2 M3 M4. generalize (shf l) as sh. generalize dependent (Zlength l). intros len Hln' sh DT M1 M2 M3 M4.
  set (d := 2 * (2 + 3 * nv)). set (d2 := 2 * (4 + 3 * nv + 3 * nt)).
  assert (P9 : 0 <= d) by (unfold d; lia). assert (P10 : d + 2 * (2 + 3 * nt) <= 4294967295) by (unfold d; lia).
  assert (P11 : 0 <= d <= Ptrofs.max_unsigned) by (change Ptrofs.max_unsigned with 4294967295; unfold d; lia).
  assert (P12 : 0 <= d2 <= Ptrofs.max_unsigned) by (change Ptrofs.max_unsigned with 4294967295; unfold d2; lia).
  assert (P13 : 0 <= 2 + 3 * nv < len) by lia. assert (P14 : 0 <= 4 + 3 * nv + 3 * nt < len) by lia.
  assert (P15 : d + 4 + 6 * nt = d2) by (unfold d, d2; lia).
  assert (DL : forall i, 0 <= i < 2 + 3 * nt -> 0 <= 2 + 3 * nv + i < len /\ 0 + 2 * (2 + 3 * nv + i) = d + 2 * i) by (intros i Hi; unfold d; lia).
  assert (P16 : sh (2 + 3 * nv + 0) = 0) by (replace (2 + 3 * nv + 0) with (2 + 3 * nv) by lia; exact M2).
  assert (P17 : sh (2 + 3 * nv + 1) - nt = 0) by (replace (2 + 3 * nv + 1) with (3 + 3 * nv) by lia; lia).
  assert (P20 : 0 + 2 * (2 + 3 * nv) <= 4294967295) by lia. assert (P21 : 0 <= 1 < len) by lia.
  clear Hln'.
  assert (NBg : forall g, In g (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr) -> Pos.eqb gB g = false).
  { intros g Ig. pose proof (proj1 (forallb_forall _ _) GB g Ig) as Q. cbv beta in Q. apply negb_true_iff in Q. exact Q. }
  assert (Bn : forall g b, In g (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr) -> Genv.find_symbol ge g = Some b -> B <> b)
    by (intros g b Ig E; exact (ne_sym ge _ _ _ _ SB E (NBg g Ig))).
  assert (ObP : Ob <> P) by exact (Gl _ _ Sob). assert (BP : B <> P) by exact (Gl _ _ SB).
  assert (BO : B <> Ob) by (apply (Bn _ _ (or_introl eq_refl) Sob)).
  assert (coO : bco <> Ob) by exact (ne_sym ge _ _ _ _ Sco Sob eq_refl).
  assert (Inl : forall g, In g ldr -> In g (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr)) by (intros g Ig; right; right; exact Ig).
  assert (NB : sep B [bdp; bna; bsa]).
  { intros [E | [E | [E | []]]]; symmetry in E; revert E.
    - apply (Bn SL._gDynamicSurfacePartition); [ apply Inl, ldr_part; cbn; auto | exact Sdp ].
    - apply (Bn SL._gSurfaceNodesAllocated); [ apply Inl; inl | exact Sna ].
    - apply (Bn SL._gSurfacesAllocated); [ apply Inl; inl | exact Ssa ]. }
  assert (NO : sep Ob [P; bnp; bna; bdp; bsa; bsp; bco]).
  { pose proof (Nob ge P bnp bna bdp Snp Sna Sdp Gl Ob Sob) as (O0 & O1 & O2 & O3). pose proof (Nob2 ge bsp bsa bco Ssp Ssa Sco Ob Sob) as (O4 & O5 & O6).
    cbn [sep In]. intros I. repeat destruct I as [I | I]; try contradiction; congruence. }
  pose proof (GV _ _ Sob) as VO. pose proof (GV _ _ SB) as VB. pose proof (GV _ _ Sco) as Vco. pose proof (k_vP _ _ _ _ _ _ _ _ _ _ _ _ _ K0) as VP.
  assert (M1' : sh 1 - nv = 0) by lia. assert (M3' : sh (3 + 3 * nv) - nt = 0) by lia. clear M1 M3.
  fstartv SL.f_load_object_collision_model.
  assert (M1 : sh 1 = nv) by lia. clear M1' M3'.
  match goal with A1 : Mem.alloc m 0 _ = (?x, ?b), A2 : Mem.alloc ?x 0 _ = (?y, ?b'), A3 : Mem.alloc ?y 0 _ = (?z, ?b'') |- _ =>
    rename b into Bf; rename b' into V; rename b'' into C; rename A1 into Al1; rename A2 into Al2; rename A3 into Al3; rename x into ma; rename y into mb; rename z into mc end.
  assert (Nf : ~ Mem.valid_block m Bf) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (Va : forall b, Mem.valid_block m b -> Mem.valid_block ma b) by (intros; eapply Mem.valid_block_alloc; eassumption).
  assert (Vb : forall b, Mem.valid_block ma b -> Mem.valid_block mb b) by (intros; eapply Mem.valid_block_alloc; eassumption).
  assert (NV0 : ~ Mem.valid_block ma V) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (NC0 : ~ Mem.valid_block mb C) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (VVb : Mem.valid_block mb V) by (eapply Mem.valid_new_block; eassumption).
  assert (NV : ~ Mem.valid_block m V) by auto. assert (NC : ~ Mem.valid_block m C) by auto.
  assert (VC : V <> C) by (intros ->; exact (NC0 VVb)).
  set (X := fun b z => Fall b z \/ ~ Mem.valid_block m b).
  (* a step that leaves the pools, the lists, the counters and the slot's first word alone *)
  assert (KX : forall (Y : reg) A mm mm' a, K A mm a -> fr Y mm mm' ->
     (forall b z, Y b z -> (b = Ob /\ ~ oo <= z < oo + 4) \/ ~ Mem.valid_block m b) -> K A mm' a).
  { intros Y A0 m1 m2 a0 K1 R HY. eapply kc_fr; [ exact Hoo | exact K1 | exact R | ].
    intros b z _ I. apply HY in I. destruct I as [(-> & I) | I].
    - do 6 (split; [ apply (sep_ne _ _ _ NO); inx | ]). intros (_ & I'). exact (I I').
    - split; [ intros ->; exact (I VP) | ]. split; [ intros ->; exact (I (GV _ _ Sdp)) | ]. split; [ intros ->; exact (I (GV _ _ Snp)) | ].
      split; [ intros ->; exact (I (GV _ _ Ssp)) | ]. split; [ intros ->; exact (I (GV _ _ Ssa)) | ]. split; [ intros ->; exact (I Vco) | ].
      intros (-> & _). exact (I VO). }
  assert (F0 : fr (fun _ _ => False) m mc).
  { eapply fr_trans; [ eapply fr_alloc; exact Al1 | eapply fr_trans; [ eapply fr_alloc; exact Al2 | eapply fr_alloc; exact Al3 ] ]. }
  assert (Kmc : K A mc a) by (exact (KX _ _ _ _ _ K0 F0 (fun b z I => False_ind _ I))).
  assert (Gmc : fr X m mc) by (eapply fr_impl; [ | exact F0 ]; intros b z _ []).
  assert (LC0 : Mem.load Mint32 mc Ob (oo + 536) = Some (Vptr B (Ptrofs.repr 0))) by (exact (fr_keep _ _ _ _ _ _ _ F0 LC (fun _ _ I => I))).
  clear Al1 Al2 Al3 Va Vb NV0 NC0 VVb ma mb F0 K0 LC.
  assert (NqB : forall z, ~ X B z) by (intros z [[I | [I | [I | [I | (I & _)]]]] | I]; [ exact (BP I) | revert I; apply (sep_ne _ _ _ NB); inx | revert I; apply (sep_ne _ _ _ NB); inx | revert I; apply (sep_ne _ _ _ NB); inx | exact (BO I) | exact (I VB) ]).
  assert (NcoC : bco <> C) by (intros E; rewrite E in Vco; exact (NC Vco)).
  assert (NOC : Ob <> C) by (intros E; rewrite E in VO; exact (NC VO)).
  assert (NBC : B <> C) by (intros E; rewrite E in VB; exact (NC VB)).
  assert (NBV : B <> V) by (intros E; rewrite E in VB; exact (NV VB)).
  assert (NcoV : bco <> V) by (intros E; rewrite E in Vco; exact (NV Vco)).
  set (St := fun mm => fr X m mm /\ K A mm a /\ Mem.load Mint32 mm C 0 = Some (Vptr B (Ptrofs.repr 0))).
  assert (Cst : forall m1 m2 z v, Mem.store Mint32 m1 C z v = Some m2 -> fr X m1 m2 /\ fr (fun b _ => b = C) m1 m2).
  { intros m1 m2 z v S. split; (eapply fr_store; [ exact S | intros i _ ]); [ right; exact NC | reflexivity ]. }
  assert (CY : forall b (z : Z), b = C -> (b = Ob /\ ~ oo <= z < oo + 4) \/ ~ Mem.valid_block m b) by (intros b z ->; right; exact NC).
  pose proof (k_co _ _ _ _ _ _ _ _ _ _ _ _ _ Kmc) as LO0.
  stp. stp. stp. gl. evs. lds. stp. stp. lds. stp. split; [ reflexivity | ]. evs. stov.
  match goal with S : Mem.store _ mc C 0 _ = Some ?x |- _ => rename x into m1; destruct (Cst _ _ _ _ S) as (R1 & R2);
    assert (S1 : St m1) by (split; [ eapply fr_trans; [ exact Gmc | exact R1 ] | split; [ exact (KX _ _ _ _ _ Kmc R2 CY) | assumption ] ]); clear S R1 R2 end.
  repeat match goal with Q : Mem.load _ m1 _ _ = _ |- _ => clear Q end. clear Kmc Gmc.
  forget. stp. stp. sany. sany. stp. stp. sany. sany. forget.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m1).
  { stp. sany. stp. sany. stp. anyvs. apply cond_any; [ | stp; split; reflexivity ].
    stp. stp. sany. stp. sany. stp. anyvs. callee (f_dist _ F2) mx EV. apply (dist_run ge Hcenv Hsq) in EV as ->. sany. split; reflexivity. }
  intros o Lx mm (-> & ->). forget. clear Lx.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ St mm).
  { pose proof (k_co _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 S1))) as LO1. stp. sany. stp. sany. stp. anyvs. apply cond_any; [ | stp; split; [ reflexivity | exact S1 ] ].
    stp. stp. gl. evs. lds. stp. sany. stp. sany. stp. split; [ reflexivity | ]. evs. anyvs.
    intros m2 S. ofs S. split; [ reflexivity | ]. destruct S1 as (Fm & Km & LCm).
    assert (R : fr (rng Ob (oo + 412) 4) m1 m2) by (eapply fr_store; [ exact S | cbn [size_chunk]; intros i Hi; split; [ reflexivity | lia ] ]).
    split; [ | split ].
    - eapply fr_trans; [ exact Fm | eapply fr_impl; [ | exact R ] ]. intros b z _ (-> & I). left. right. right. right. right. split; [ reflexivity | lia ].
    - apply (KX _ _ _ _ _ Km R). intros b z (-> & I). left. split; [ reflexivity | lia ].
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact LCm | left; congruence ]. }
  clear S1 m1. intros o Lx m1 (-> & S1). forget. clear Lx.
  (* load, or not *)
  set (a2 := a + (if OW.tsa ge m then 0 else nt)).
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ exists A' a', a <= a' <= a2 /\ fr X m mm /\ K A' mm a').
  { apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m1 /\ (OW.tsa ge m = true -> lsub [(SL._t'3, Vint (Int.repr 0))] L)).
    { destruct (OW.tsa ge m) eqn:TS.
      - unfold OW.tsa in TS. change surface_load._gTimeStopState with SL._gTimeStopState in TS.
        destruct (Genv.find_symbol ge SL._gTimeStopState) as [bts|] eqn:Sts; [ | discriminate TS ].
        destruct (Mem.load Mint32 m bts 0) as [[| x | | | | ]|] eqn:Lts; try discriminate TS. apply negb_true_iff in TS.
        assert (Lt1 : Mem.load Mint32 m1 bts 0 = Some (Vint x)).
        { apply (fr_keep _ _ _ _ _ _ _ (proj1 S1) Lts). intros i _ [[I | [I | [I | [I | (I & _)]]]] | I]; [ .. | exact (I (GV _ _ Sts)) ]; revert I;
            [ exact (Gl _ _ Sts) | exact (ne_sym ge _ _ _ _ Sts Sdp eq_refl) | exact (ne_sym ge _ _ _ _ Sts Sna eq_refl) | exact (ne_sym ge _ _ _ _ Sts Ssa eq_refl) | exact (ne_sym ge _ _ _ _ Sts Sob eq_refl) ]. }
        stp. stp. stp. gl. evs. lds. stp.
        intros v6 E6. change (Some (Vint (Int.repr 64)) = Some v6) in E6. injection E6 as <-.
        intros v7 E7. change (Some (Vint (Int.and x (Int.repr 64))) = Some v7) in E7. injection E7 as <-.
        intros v8 E8. change (Some (Val.of_bool (negb (negb (Int.eq (Int.and x (Int.repr 64)) Int.zero)))) = Some v8) in E8. rewrite TS in E8. change (Some (Vint Int.zero) = Some v8) in E8. injection E8 as <-.
        evs. stp. stp. stp. split; [ reflexivity | split; [ reflexivity | intros _; known ] ].
      - assert (Tr : forall L : lenv, false = true -> lsub [(SL._t'3, Vint (Int.repr 0))] L) by discriminate.
        stp. stp. sany. stp. anyvs. apply cond_any; sany; forget; (stp; intros vc; apply cond_any; [ stp; sany; stp; sany; sany | sany ]); auto. }
    intros o Lx mm (-> & -> & Tz). destruct S1 as (Fm & Km & LCm). destruct (OW.tsa ge m) eqn:TS.
    { apply (wp_weak _ _ _ _ _ _ _ (Tz eq_refl)). stp. stp. split; [ reflexivity | exists A, a; split; [ unfold a2; lia | exact (conj Fm Km) ] ]. }
    clear Tz. forget. clear Lx. stp. intros v3. apply cond_any; [ | stp; split; [ reflexivity | exists A, a; split; [ unfold a2; lia | exact (conj Fm Km) ] ] ].
    pose proof (dat_keep _ _ _ _ _ _ _ Fm (fun z _ => NqB z) DT) as DT1. pose proof (k_co _ _ _ _ _ _ _ _ _ _ _ _ _ Km) as LO1.
    stp. stp. stp. lv. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov.
    match goal with S : Mem.store _ m1 C 0 _ = Some ?x |- _ => rename x into m2; destruct (Cst _ _ _ _ S) as (R1 & R2); clear S end.
    match goal with Q : Mem.load Mint32 m2 C 0 = Some (Vptr B (Ptrofs.repr ?x)) |- _ => replace x with 2 in Q by reflexivity; rename Q into LC2 end.
    pose proof (KX _ _ _ _ _ Km R2 CY) as K2. pose proof (fr_trans _ _ _ _ Fm R1) as G2.
    pose proof (dat_keep _ _ _ _ _ _ _ G2 (fun z _ => NqB z) DT) as DT2. pose proof (k_co _ _ _ _ _ _ _ _ _ _ _ _ _ K2) as LO2'.
    destruct (DT2 1 P21) as (LN & _). rewrite M1 in LN. change (0 + 2 * 1) with (0 + 2) in LN.
    repeat match goal with Q : Mem.load _ m2 _ _ = _ |- _ => first [ constr_eq Q LO2'; fail 1 | constr_eq Q LC2; fail 1 | constr_eq Q LN; fail 1 | clear Q ] end.
    clear DT1 Km Fm R1 R2. forget. stp. stp. lv. lv. pcast. callee (f_tov _ F2) mt EV.
    apply (tov_fr ge Hcenv Ob oo Hoo (f_rot _ F2) (f_bld _ F2) (f_scl _ F2) bco Sco coO m2 _ mt _ V C B 0 nv Hnv (Z.le_refl 0) P20
      (not_eq_sym NOC) BO NBV NBC VC NcoV NcoC LN LC2 LO2') in EV as (F3 & LC3).
    assert (Gt : fr X m mt).
    { eapply fr_trans; [ exact G2 | eapply fr_impl; [ | exact F3 ] ]. intros b z _ [-> | [(-> & _) | [(-> & I) | (-> & I)]]]; [ right; exact NV | right; exact NC | | ];
        (left; right; right; right; right; split; [ reflexivity | lia ]). }
    assert (Kt : K A mt a).
    { apply (KX _ _ _ _ _ K2 F3). intros b z [-> | [(-> & _) | [(-> & I) | (-> & I)]]]; [ right; exact NV | right; exact NC | | ]; (left; split; [ reflexivity | lia ]). }
    pose proof (dat_keep _ _ _ _ _ _ _ Gt (fun z _ => NqB z) DT) as DTt.
    clear G2 K2 LN DT2 LC2 LO2' F3 m1 m2.
    assert (NCP : C <> P /\ forall g, Genv.find_symbol ge g <> Some C) by (split; [ congruence | intros g E; exact (NC (GV _ _ E)) ]).
    apply wp_loop with (I := fun _ mm => mm = mt \/ exists A' a', a <= a' <= a2 /\ fr X m mm /\ K A' mm a' /\ Mem.load Mint32 mm C 0 = Some (Vptr B (Ptrofs.repr d2))).
    { left. reflexivity. }
    intros Lx mm I. forget. clear Lx. destruct I as [-> | (A' & a' & Ha' & G' & K' & LC')].
    - destruct (DTt (2 + 3 * nv) P13) as (LT & _). rewrite M2 in LT. change (0 + 2 * (2 + 3 * nv)) with d in LT, LC3.
      stp. stp. stp. lv. intros v12 E12. change (Mem.load Mint32 mt C 0 = Some v12) in E12. rewrite LC3 in E12. injection E12 as <-. evs.
      stp. stp. intros v13 E13. rewrite (Ptrofs.unsigned_repr d P11), LT in E13. injection E13 as <-. evs.
      stp. change (negb (Int.eq (Int.repr 0) (Int.repr 65))) with true. evs. stp. stp. lv. lv. pcast. callee (f_los _ F2) mu EV.
      assert (DTs : dat mt B d (2 + 3 * nt) (fun i => sh (2 + 3 * nv + i))).
      { intros i Hi. destruct (DL i Hi) as (I1 & I2). rewrite <- I2. exact (DTt _ I1). }
      apply (surfs_ctr ge Hcenv P no so bnp bsp bna bsa bdp bco Snp Ssp Sna Ssa Sdp Sco Gl F Hsq Ob oo Sob Hoo V C B NCP
               (conj NBC (conj BP (conj (sep_ne _ _ bdp NB ltac:(inx)) (conj (sep_ne _ _ bna NB ltac:(inx)) (conj (sep_ne _ _ bsa NB ltac:(inx)) BO)))))
               A mt _ mu _ a d nt (fun i => sh (2 + 3 * nv + i)) (proj1 Hnt) P9 P10 (proj2 Hnt) P16 (proj1 (Z.sub_move_0_r _ _) P17) DTs LC3 Kt) in EV as (A1 & a1 & Ha1 & K1 & G1 & LC1).
      stp. right. exists A1, a1. split; [ exact Ha1 | split; [ | split; [ exact K1 | rewrite <- P15; exact LC1 ] ] ].
      eapply fr_trans; [ exact Gt | eapply fr_impl; [ | exact G1 ] ].
      intros b z _ [[I | [I | [I | [I | (-> & I)]]]] | (-> & _)]; [ left; left; exact I | left; right; left; exact I | left; right; right; left; exact I | left; right; right; right; left; exact I | | right; exact NC ].
      left; right; right; right; right; split; [ reflexivity | lia ].
    - pose proof (dat_keep _ _ _ _ _ _ _ G' (fun z _ => NqB z) DT) as DT'.
      destruct (DT' (4 + 3 * nv + 3 * nt) P14) as (LT & _). rewrite M4 in LT. change (0 + 2 * (4 + 3 * nv + 3 * nt)) with d2 in LT.
      stp. stp. stp. lv. intros v12 E12. change (Mem.load Mint32 mm C 0 = Some v12) in E12. rewrite LC' in E12. injection E12 as <-. evs.
      stp. stp. intros v13 E13. rewrite (Ptrofs.unsigned_repr d2 P12), LT in E13. injection E13 as <-. evs.
      stp. change (negb (Int.eq (Int.repr 65) (Int.repr 65))) with false. evs. stp.
      split; [ reflexivity | exists A', a'; exact (conj Ha' (conj G' K')) ]. }
  clear S1 m1. intros o Lx mm (-> & A' & a' & Ha' & G' & K'). forget. clear Lx.
  pose proof (k_co _ _ _ _ _ _ _ _ _ _ _ _ _ K') as LOe.
  apply wp_impl with (Q := fun o (_ : lenv) mz => o = Out_normal /\ fr (rng Ob (oo + 2) 2) mm mz).
  { stp. sany. stp. sany. stp. anyvs. apply cond_any;
      (stp; stp; gl; evs; lds; stp; sany; stp; sany; stp; split; [ reflexivity | ]; evs; anyvs;
       let S := fresh "S" in intros mz S; ofs S; split; [ reflexivity | ]; eapply fr_store; [ exact S | ]; cbn [size_chunk]; intros i Hi; split; [ reflexivity | lia ]). }
  intros o Lx mz (-> & Fz). unfold Post; evs. intros mf Hf. apply fr_frees in Hf.
  assert (Fl2 : fr (fun b _ => ~ Mem.valid_block m b) mz mf) by (eapply fr_impl; [ | exact Hf ]; intros b z _ I; inb I; subst b; first [ exact NV | exact NC | intros Q; congruence | assumption ]).
  split.
  - apply fr_new. eapply fr_trans; [ exact G' | eapply fr_trans; [ eapply fr_impl; [ | exact Fz ] | eapply fr_impl; [ | exact Fl2 ] ] ].
    + intros b z _ (-> & I). left. right. right. right. right. split; [ reflexivity | lia ].
    + intros b z _ I. right. exact I.
  - exists a'. split; [ exact Ha' | ].
    apply (fr_keep _ _ _ _ _ _ _ Fl2); [ | intros i _ I; exact (I (GV _ _ Ssa)) ].
    apply (fr_keep _ _ _ _ _ _ _ Fz (k_sa _ _ _ _ _ _ _ _ _ _ _ _ _ K')). intros i _ (E & _). revert E. apply not_eq_sym. apply (sep_ne _ _ _ NO). inx.
Qed.
End MESH.

Theorem box_ctr : forall B, Genv.find_symbol ge OW.BOXM = Some B -> forall A m t m' vr a,
  (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b) -> OW.mesh_ok ge OW.BOXM (WMotRLevel.shorts WMotRLevel.box_init) m ->
  K A m a -> Mem.load Mint32 m Ob (oo + 536) = Some (Vptr B (Ptrofs.repr 0)) ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr ->
  fr Fall m m' /\ exists a', a <= a' <= a + (if OW.tsa ge m then 0 else OW.D_BOX) /\ Mem.load Mint32 m' bsa 0 = Some (Vint (Int.repr a')).
Proof.
  intros B SB A m t m' vr a GV MO K0 LC. destruct meshes_side as (G1 & _ & M1 & _ & Z1 & _).
  apply (load_ctr B OW.BOXM (WMotRLevel.shorts WMotRLevel.box_init) 8 12 2 SB G1 M1 ltac:(rewrite Z1; lia) ltac:(lia) A m t m' vr a GV K0 LC).
  exact (mesh_dat _ _ _ _ _ MO SB (proj1 meshes_s16)).
Qed.
Theorem lid_ctr : forall B, Genv.find_symbol ge OW.LIDM = Some B -> forall A m t m' vr a,
  (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b) -> OW.mesh_ok ge OW.LIDM (WMotRLevel.shorts WMotRLevel.lid_init) m ->
  K A m a -> Mem.load Mint32 m Ob (oo + 536) = Some (Vptr B (Ptrofs.repr 0)) ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr ->
  fr Fall m m' /\ exists a', a <= a' <= a + (if OW.tsa ge m then 0 else OW.D_LID) /\ Mem.load Mint32 m' bsa 0 = Some (Vint (Int.repr a')).
Proof.
  intros B SB A m t m' vr a GV MO K0 LC. destruct meshes_side as (_ & G1 & _ & M1 & _ & Z1).
  apply (load_ctr B OW.LIDM (WMotRLevel.shorts WMotRLevel.lid_init) 4 2 1 SB G1 M1 ltac:(rewrite Z1; lia) ltac:(lia) A m t m' vr a GV K0 LC).
  exact (mesh_dat _ _ _ _ _ MO SB (proj2 meshes_s16)).
Qed.
End O.
