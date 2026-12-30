(* LoadTy.v -- LoadAdds.load_adds, and beside it: every new surface slot has type 0 (SURFACE_DEFAULT), which FloorExec.styp asks.     *)
(* The walks are SurfAdds.surfaces_adds and LoadAdds.load_adds word for word, over adds /\ ty in place of adds: with ty inside       *)
(* SurfPut.adds this file goes away (about 3.8 CPU-hours of dependents to rebuild).                                                  *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers object_list_processor memory.
From SM64.Proofs.WMotRRequiresA Require WMotRLevel ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLists SurfLeaves SurfAdd SurfFloat SurfXf SurfVerts SurfWind SurfTov SurfRead SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
From SM64.Proofs.WMotRRequiresA Require Import SurfLocm.
From SM64.Proofs.WMotRRequiresA Require Import WallProj SurfWhich SurfFull SurfPut SurfAdds LoadAdds.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.

Definition ty (P : block) (so : ptrofs) (m : mem) (a a' : Z) : Prop :=
  forall i, a <= i < a' -> Mem.load Mint16signed m P (Ptrofs.unsigned so + 48 * i) = Some (Vint (Int.repr 0)).
Definition addsT (ge : genv) (P : block) (no so : ptrofs) (bdp : block) (Tv : vx -> Prop) (m m' : mem) (a a' : Z) : Prop :=
  adds ge P no so bdp Tv m m' a a' /\ ty P so m' a a'.
Lemma adT_sep : forall ge P no so bdp Tv m m' a a', addsT ge P no so bdp Tv m m' a a' -> sep1 ge P no bdp m'.
Proof. intros ge P no so bdp Tv m m' a a' (A & _). exact (SurfPut.ad_sep _ _ _ _ _ _ _ _ _ _ A). Qed.

Section O.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variable P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Notation S0 := (Ptrofs.unsigned so).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp bco : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Sco : Genv.find_symbol ge SL._gCurrentObject = Some bco.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variable lo : Z.
Hypothesis Hlo : 0 <= lo.
Hypothesis F : fns ge.
Hypothesis Hsq : forall va m v m', calls ge SL._sqrtf va m v m' -> m' = m.
Hypothesis Hsv : forall x m v m', sqrt_in x = true -> calls ge SL._sqrtf [Vsingle x] m v m' -> v = Vsingle (Float32.sqrt x).

Notation lst := (lst ge P no so bnp bsp bna bsa bdp lo).
Notation Fld := (Fld P no so bna bsa bdp lo).
Notation grew := (grew ge P no so bnp bsp bna bsa bdp lo).
Notation apart := (apart ge P).
Notation sepP := (sep1 ge P no bdp).
Notation addsP := (addsT ge P no so bdp).
Notation tri := (tri P so).
Notation far := (far P bna bsa bdp).
Notation f_node := (f_node ge). Notation f_cell := (f_cell ge). Notation f_min := (f_min ge). Notation f_max := (f_max ge). Notation f_low := (f_low ge).
Notation f_upp := (f_upp ge). Notation f_surf := (f_surf ge). Notation f_add := (f_add ge). Notation f_read := (f_read ge). Notation f_force := (f_force ge).
Notation f_nocam := (f_nocam ge). Notation f_seg := (f_seg ge).

Lemma quiet_adds : forall Tv X m m' n a, apart X -> lst m n a -> fr X m m' -> sepP m -> addsP Tv m m' a a.
Proof.
  intros Tv X m m' n a AX L H S. split; [ exact (SurfAdds.quiet_adds ge P no so LY bnp bsp bna bsa bdp lo Tv X m m' n a AX L H S) | intros i Hi; lia ].
Qed.
Lemma trans_adds : forall Tv X m1 m2 m3 n2 n3 a1 a2 a3 obj c, apart X -> 0 <= n2 -> lo <= n2 -> 0 <= a1 <= a2 -> a2 <= a3 -> n3 <= 7000 -> lst m2 n2 a2 ->
  grew X m2 m3 n2 n3 a2 a3 obj c -> addsP Tv m1 m2 a1 a2 -> addsP Tv m2 m3 a2 a3 -> addsP Tv m1 m3 a1 a3.
Proof.
  intros Tv X m1 m2 m3 n2 n3 a1 a2 a3 obj c AX N1 N2 A1 A2 N3 L G (B1 & T1) (B2 & T2).
  split; [ exact (SurfAdds.trans_adds ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo Tv X m1 m2 m3 n2 n3 a1 a2 a3 obj c AX N1 N2 A1 A2 N3 L G B1 B2) | ].
  intros i Hi. destruct (Z_lt_dec i a2) as [Lt | Ge]; [ | apply T2; lia ]. rewrite <- (T1 i ltac:(lia)). pose proof (lay no so LY) as Hl.
  pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as Gn.
  apply (fr_load _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ L)). cbn [size_chunk].
  intros z Hz [[(E & _) | [(E & _) | [(_ & I) | [(k & K & _ & I) | [(_ & I) | (E & _)]]]]] | I].
  - exact (Gl _ _ Sna (eq_sym E)).
  - exact (Gl _ _ Ssa (eq_sym E)).
  - lia.
  - lia.
  - lia.
  - exact (Gl _ _ Sdp (eq_sym E)).
  - exact (proj1 (AX _ _ I) eq_refl).
Qed.
Lemma surf_ty : forall X m mq m' t vr n a tr c, apart X -> 0 <= n -> lo <= n -> 0 <= a < 2300 -> n + 4 <= 7000 ->
  -20000 <= c 0 <= 20000 -> -20000 <= c 2 <= 20000 -> 1 <= c 3 <= 2 -> lst m n a ->
  fr (fun b z => rng bsa 0 4 b z \/ rng P (S0 + 48 * a) 48 b z \/ X b z) m mq -> nears c tr -> tri mq a tr (fl8 false) ->
  eval_funcall function_entry2 ge mq (Internal SL.f_add_surface) [Vptr P (Ptrofs.repr (S0 + 48 * a)); Vint (Int.repr 1)] t m' vr ->
  Mem.load Mint16signed m' P (S0 + 48 * a) = Mem.load Mint16signed mq P (S0 + 48 * a).
Proof.
  intros X m mq m' t vr n a tr c AX H1 H2 H3 H4 C0 C2 Hr L H NR TR EV. pose proof (lay no so LY) as Hl.
  set (Q := fun b z => rng bsa 0 4 b z \/ rng P (S0 + 48 * a) 48 b z \/ X b z) in *.
  assert (Pne : forall id bp, phead ge id bp -> bp <> P /\ bp <> bna /\ bp <> bsa) by (exact (ph_ne ge P bna bsa Sna Ssa Gl)).
  assert (NQ1 : forall id bp z, phead ge id bp -> ~ Q bp z).
  { intros id bp z Hp [(E & _) | [(E & _) | I]]; [ exact (proj2 (proj2 (Pne _ _ Hp)) E) | exact (proj1 (Pne _ _ Hp) E) | exact (proj2 (AX _ _ I) _ (ldr_part _ (proj1 Hp)) (proj2 Hp)) ]. }
  assert (NQ2 : forall z, N0 <= z < N0 + 56000 -> ~ Q P z).
  { intros z Hz [(E & _) | [(_ & I) | I]]; [ exact (Gl _ _ Ssa (eq_sym E)) | lia | exact (proj1 (AX _ _ I) eq_refl) ]. }
  assert (NQ3 : forall g b z, In g ldr -> Genv.find_symbol ge g = Some b -> b <> bsa -> ~ Q b z).
  { intros g b z Ig E Nb [(E1 & _) | [(E1 & _) | I]]; [ exact (Nb E1) | exact (Gl _ _ E E1) | exact (proj2 (AX _ _ I) _ Ig E) ]. }
  pose proof (ne_sym ge _ _ _ _ Snp Ssa eq_refl) as D1. pose proof (ne_sym ge _ _ _ _ Sna Ssa eq_refl) as D3.
  set (sf := Vptr P (Ptrofs.repr (S0 + 48 * a))) in *.
  assert (Wsf : forall s, sf = s -> srf P so (a + 1) s) by (intros s <-; exists a; split; [ lia | reflexivity ]).
  pose proof (pgrow_quiet ge P no so LY bnp bsp bna bsa bdp lo Q m mq n a (eq sf) L H NQ1 NQ2) as Pg0.
  assert (Ok : part_ok ge P no so mq n 2300).
  { apply (pgrow_ok ge P no so m mq n n a 2300 (eq sf)); [ lia | lia | | exact (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L) | exact Pg0 ].
    intros s E. destruct (Wsf s E) as (i & Hi & ->). exists i. split; [ lia | reflexivity ]. }
  pose proof (pgrow_lo ge P no bdp Sdp m mq n n (eq sf) lo H2 (l_lo _ _ _ _ _ _ _ _ _ _ _ _ _ L) Pg0) as Lo2.
  assert (Inp : In SL._sSurfaceNodePool ldr) by (unfold ldr; cbn [app In]; tauto). assert (Ina : In SL._gSurfaceNodesAllocated ldr) by (unfold ldr; cbn [app In]; tauto).
  pose proof (fr_keep _ _ _ _ _ _ _ H (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L) (fun i _ => NQ3 _ _ i Inp Snp D1)) as Lnp.
  pose proof (fr_keep _ _ _ _ _ _ _ H (l_na _ _ _ _ _ _ _ _ _ _ _ _ _ L) (fun i _ => NQ3 _ _ i Ina Sna D3)) as Lna.
  destruct NR as ((R1 & _ & R2) & (R3 & _ & R4) & (R5 & _ & R6)). unfold near in *.
  assert (NC : ncells (tx1 tr) (tx2 tr) (tx3 tr) (tz1 tr) (tz2 tr) (tz3 tr) <= 4) by (apply ncells_4; unfold min3, max3; lia).
  pose proof (ncells_256 (tx1 tr) (tx2 tr) (tx3 tr) (tz1 tr) (tz2 tr) (tz3 tr)) as NC0.
  destruct TR as [T1 _ T2 T3 _ T4 T5 _ T6 _ T7 _ _ _ _ _]. unfold wd in *.
  unshelve epose proof (add_surface_run ge Hcenv P no so LY bnp bna bsa bdp Snp Sna Ssa Sdp Gl lo Hlo (f_node F) (f_cell F) (f_min F) (f_max F) (f_low F) (f_upp F)
    mq mq t m' vr n n a a (a + 1) (eq sf) (tx1 tr) (tx2 tr) (tx3 tr) (tz1 tr) (tz2 tr) (tz3 tr) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EV) as EV2.
  all: try assumption; try reflexivity; try (unfold OW.SP_CAP, OW.NP_CAP, s16; lia).
  all: try (eexists; exact T7).
  { intros s E; destruct (Wsf s E) as (i & Hi & ->); exists i; split; [ unfold OW.SP_CAP; lia | reflexivity ]. }
  { constructor; [ lia | exact Lnp | exact Lna | exact Ok | exact Lo2 | apply ch_nil | exact (pgrow_refl ge P no so mq n _ _ Ok) ]. }
  destruct EV2 as [_ _ _ _ _ Ch _]. set (n' := n + _) in Ch. assert (Hn' : n <= n' <= n + 4) by (unfold n'; lia). clearbody n'.
  apply (chain_load _ Mint16signed P (S0 + 48 * a) _ _) with (2 := Ch). intros ch b z v w. cbn [size_chunk].
  destruct w as [(-> & _) | [(-> & W1 & W2) | [(-> & -> & (k & K & _ & ->) & _) | [(-> & -> & i & Hi & ->) | (-> & _)]]]].
  - left. intros E. exact (Gl _ _ Sna E).
  - right. lia.
  - right. cbn [size_chunk]. lia.
  - right. cbn [size_chunk]. lia.
  - left. intros E. exact (Gl _ _ Sdp E).
Qed.
Lemma surf_add : forall X m mq m' t vr n a c tr (Tv : vx -> Prop), apart X -> 0 <= n -> lo <= n -> 0 <= a < 2300 -> n + 4 <= 7000 ->
  -20000 <= c 0 <= 20000 -> -20000 <= c 2 <= 20000 -> 1 <= c 3 <= 2 -> lst m n a ->
  fr (fun b z => rng bsa 0 4 b z \/ rng P (S0 + 48 * a) 48 b z \/ X b z) m mq -> sepP m -> Tv tr -> nears c tr -> tri mq a tr (fl8 false) ->
  eval_funcall function_entry2 ge mq (Internal SL.f_add_surface) [Vptr P (Ptrofs.repr (S0 + 48 * a)); Vint (Int.repr 1)] t m' vr ->
  Mem.load Mint16signed mq P (S0 + 48 * a) = Some (Vint (Int.repr 0)) -> addsP Tv m m' a (a + 1).
Proof.
  intros X m mq m' t vr n a c tr Tv AX H1 H2 H3 H4 C0 C2 Hr L H SP HT NR TR EV T0.
  split; [ exact (SurfAdds.surf_add ge Hcenv P no so LY bnp bsp bna bsa bdp Snp Sna Ssa Sdp Gl lo Hlo F X m mq m' t vr n a c tr Tv AX H1 H2 H3 H4 C0 C2 Hr L H SP HT NR TR EV) | ].
  intros i Hi. replace i with a by lia. rewrite (surf_ty X m mq m' t vr n a tr c AX H1 H2 H3 H4 C0 C2 Hr L H NR TR EV). exact T0.
Qed.
Local Notation nocam0 := (SurfAdds.nocam0 ge Hcenv).

Variables (V C B : block).
Hypothesis NCP : C <> P /\ forall g, Genv.find_symbol ge g <> Some C.
Hypothesis NVP : V <> P /\ V <> C /\ forall g, Genv.find_symbol ge g <> Some V.
Hypothesis NBP : B <> P /\ B <> C /\ B <> bna /\ B <> bsa /\ B <> bdp.
Local Notation Xc := (SurfObj.Xc C).
(* SurfObj's names, inside this section *)
Local Notation l_np := (SurfObj.l_np ge P no so bnp bsp bna bsa bdp lo).
Local Notation l_sp := (SurfObj.l_sp ge P no so bnp bsp bna bsa bdp lo).
Local Notation l_na := (SurfObj.l_na ge P no so bnp bsp bna bsa bdp lo).
Local Notation l_sa := (SurfObj.l_sa ge P no so bnp bsp bna bsa bdp lo).
Local Notation l_ok := (SurfObj.l_ok ge P no so bnp bsp bna bsa bdp lo).
Local Notation l_lo := (SurfObj.l_lo ge P no so bnp bsp bna bsa bdp lo).
Local Notation l_vP := (SurfObj.l_vP ge P no so bnp bsp bna bsa bdp lo).
Local Notation l_vp := (SurfObj.l_vp ge P no so bnp bsp bna bsa bdp lo).
Local Notation g_a := (SurfObj.g_a ge P no so bnp bsp bna bsa bdp lo).
Local Notation g_n := (SurfObj.g_n ge P no so bnp bsp bna bsa bdp lo).
Local Notation g_fr := (SurfObj.g_fr ge P no so bnp bsp bna bsa bdp lo).
Local Notation g_pg := (SurfObj.g_pg ge P no so bnp bsp bna bsa bdp lo).
Local Notation g_st := (SurfObj.g_st ge P no so bnp bsp bna bsa bdp lo).
Local Notation g_ob := (SurfObj.g_ob ge P no so bnp bsp bna bsa bdp lo).
Local Notation g_sv := (SurfObj.g_sv ge P no so bnp bsp bna bsa bdp lo).
Local Notation grew_refl := (SurfObj.grew_refl ge P no so bnp bsp bna bsa bdp lo).
Local Notation grew_X := (SurfObj.grew_X ge P no so bnp bsp bna bsa bdp lo).
Local Notation Xc_apart := (SurfObj.Xc_apart ge P C NCP).
Local Notation none_apart := (SurfObj.none_apart ge P).
Local Notation far_Fld := (SurfObj.far_Fld P no so bna bsa bdp lo).
Local Notation far_V := (SurfObj.far_V ge P bna bsa bdp Sna Ssa Sdp V C NVP).
Local Notation far_C := (SurfObj.far_C ge P bna bsa bdp Sna Ssa Sdp C NCP).
Local Notation far_B := (SurfObj.far_B P bna bsa bdp C B NBP).
Local Notation far_co := (SurfObj.far_co ge P bna bsa bdp bco Sna Ssa Sdp Sco Gl).
Local Notation grew_quiet := (SurfObj.grew_quiet ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp lo).
Local Notation grew_trans := (SurfObj.grew_trans ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo).
Local Notation surf_step := (SurfObj.surf_step ge Hcenv P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp Gl lo Hlo F).
Local Notation seg_run := (SurfObj.seg_run ge Hcenv).
Local Notation force_run := (SurfObj.force_run ge Hcenv).
Local Notation ad_sep := (adT_sep ge P no so bdp).
Local Notation KO := (SurfObj.KO V C).
Variable U : Z -> Z -> Z -> Z -> Prop.
Notation TU c := (TU c U).
Definition KF (nt k : Z) : lenv := (SL._flags, Vint (Int.repr 1)) :: KO nt k.

Theorem surfaces_ty : forall m t m' vr n a d nt nv sh c Ob oo, 0 <= n -> lo <= n -> 0 <= a -> a + nt <= OW.SP_CAP -> n + 4 * nt <= OW.NP_CAP ->
  0 <= nt -> 0 <= nv <= 200 -> (forall j, 0 <= j < 3 -> -20000 <= c j <= 20000) -> 1 <= c 3 <= 2 -> 0 <= d -> d + 2 * (2 + 3 * nt) <= 4294967295 ->
  sh 0 = 0 -> sh 1 = nt -> (forall q, 0 <= q < 3 * nt -> 0 <= sh (2 + q) < nv) ->
  lst m n a -> dat m B d (2 + 3 * nt) sh -> verts m V nv c (224 * c 3) -> Mem.load Mint32 m C 0 = Some (Vptr B (Ptrofs.repr d)) ->
  Mem.load Mint32 m bco 0 = Some (Vptr Ob oo) ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_surfaces) [Vptr C (Ptrofs.repr 0); Vptr V (Ptrofs.repr 0)] t m' vr ->
  sepP m -> (forall i x y z, 0 <= i < nv -> s16 x -> s16 y -> s16 z -> vat m V i x y z -> U i x y z) ->
  exists n' a', a' <= a + nt /\ grew Xc m m' n n' a a' (Vptr Ob oo) c /\ Mem.load Mint32 m' C 0 = Some (Vptr B (Ptrofs.repr (d + 4 + 6 * nt)))
    /\ addsP (TU c nt sh) m m' a a'.
Proof.
  intros m t m' vr n a d nt nv sh c Ob oo H1 H2 H3 H4 H5 H6 Hnv Hc Hr Hd1 Hd2 Sh0 Sh1 Shi L DT VT LC LO H SP HU. unfold OW.SP_CAP, OW.NP_CAP in *.
  destruct (DT 0 ltac:(lia)) as (L0 & _). destruct (DT 1 ltac:(lia)) as (L1 & _). rewrite Sh0 in L0. rewrite Sh1 in L1.
  replace (d + 2 * 0) with d in L0 by lia. replace (d + 2 * 1) with (d + 2) in L1 by lia.
  assert (NCB : B <> C) by exact (proj1 (proj2 NBP)). assert (NcoC : bco <> C) by (intros ->; exact (proj2 NCP _ Sco)).
  pose proof L as L'. pose proof DT as DT'. pose proof VT as VT'. assert (LO0 : forall _ : unit, Mem.load Mint32 m bco 0 = Some (Vptr Ob oo)) by (intros _; exact LO). clear L DT VT.
  fstart SL.f_load_object_surfaces.
  stp. stp. stp. lds. stp. lds. stp. stp. stp. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov. rename S into S1.
  stp. stp. stp. lds. stp. lds. stp. stp. stp. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov. rename S into S2.
  stp. stp. stp. sx. callee (f_force F) ma EV. apply force_run in EV as (-> & ->). stp. sx.
  stp. stp. stp. sx. callee (f_nocam F) ma EV. apply nocam0 in EV as (-> & ->). stp. sx.
  stp. stp. intros vfl Efl. change (Some (Vint (Int.shl (Int.repr 1) (Int.repr 0))) = Some vfl) in Efl.
  replace (Int.shl (Int.repr 1) (Int.repr 0)) with (Int.repr 1) in Efl by (apply Int.same_if_eq; vm_compute; reflexivity). injection Efl as <-. evs.
  replace (Int.or (Int.repr 0) (Int.repr 1)) with (Int.repr 1) by (apply Int.same_if_eq; vm_compute; reflexivity). sx.
  match goal with S2 : Mem.store _ _ _ _ _ = Some ?x |- wp _ _ _ _ _ ?x => rename x into m0 end.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m0 /\
     lsub [ (SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertexData, Vptr V (Ptrofs.repr 0)); (SL._surfaceType, Vint (Int.repr 0));
            (SL._numSurfaces, Vint (Int.repr nt)); (SL._hasForce, Vint (Int.repr 0)); (SL._flags, Vint (Int.repr 1)) ] L).
  { stp. stp. intros bw _. evs. anyv. callee (f_seg F) ma EV. apply seg_run in EV as ->.
    stp. stp. gl. evs. lds. stp. stp. intros ? _. stp. anyv. apply cond_any; stp; sx; (split; [ reflexivity | split; [ reflexivity | known ] ]). }
  intros o Lx mz (-> & -> & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb Lx.
  set (obj := Vptr Ob oo) in *.
  assert (LC0 : Mem.load Mint32 m0 C 0 = Some (Vptr B (Ptrofs.repr (d + 4)))).
  { match goal with K : Mem.load Mint32 m0 C 0 = Some (Vptr B (Ptrofs.repr ?x)) |- _ => replace (d + 4) with x by lia; exact K end. }
  assert (FX0 : fr Xc m m0).
  { eapply fr_trans; eapply fr_store; try eassumption;
      intros i Hi; (split; [ reflexivity | cbn [size_chunk] in Hi; lia ]). }
  assert (G0 : grew Xc m m0 n n a a obj c).
  { exact (grew_quiet Xc m m0 n a obj c H2 Xc_apart L' FX0). }
  assert (A0 : addsP (TU c nt sh) m m0 a a) by exact (quiet_adds _ Xc m m0 n a Xc_apart L' FX0 SP).
    assert (Far : forall D mk n1 a1, far D -> D <> C -> grew Xc m mk n n1 a a1 obj c -> forall z, ~ (Fld n n1 a a1 D z \/ Xc D z)).
  { intros D mk n1 a1 FD NC _ z [I | (E & _)]; [ exact (far_Fld _ _ _ _ _ _ FD I) | exact (NC E) ]. }
  assert (LOm : Mem.load Mint32 m bco 0 = Some obj) by exact (LO0 tt).
  repeat match goal with K : Mem.load _ m0 bco _ = _ |- _ => clear K | K : Mem.load _ m0 B _ = _ |- _ => clear K | S : Mem.store _ _ _ _ _ = Some _ |- _ => clear S end.
  stp. stp.
  apply wp_loop with (I := fun L mk => exists k n1 a1, 0 <= k <= nt /\ a1 <= a + k /\ grew Xc m mk n n1 a a1 obj c
     /\ Mem.load Mint32 mk C 0 = Some (Vptr B (Ptrofs.repr (d + 4 + 6 * k))) /\ addsP (TU c nt sh) m mk a a1 /\ lsub (KF nt k) L).
  { exists 0, n, a. split; [ lia | split; [ lia | split; [ exact G0 | split; [ replace (d + 4 + 6 * 0) with (d + 4) by lia; exact LC0 | split; [ exact A0 | unfold KF, KO; cbn [app]; known ] ] ] ] ]. }
  clear LC0 G0 A0. intros Lx mk (k & n1 & a1 & Hk & Ha1 & G & LCk & AD & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb Lx. unfold KF, KO; cbn [app].
  stp. stp. rewrite lt_repr by lia. destruct (Z.ltb_spec k nt) as [Ek | Ek]; cbn [negb]; stp.
  2: { unfold Post; evs. exists n1, a1. replace k with nt in * by lia. exact (conj Ha1 (conj G (conj LCk AD))). }
  pose proof (g_a _ _ _ _ _ _ _ _ _ G) as Ga. pose proof (g_n _ _ _ _ _ _ _ _ _ G) as Gn. pose proof (g_st _ _ _ _ _ _ _ _ _ G) as Ls.
  pose proof (dat_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ G) (fun z _ => Far B mk n1 a1 far_B NCB G z) DT') as DTk.
  pose proof (verts_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ G) (fun z _ => Far V mk n1 a1 far_V (proj1 (proj2 NVP)) G z) VT') as VTk.
  pose proof (fr_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ G) LOm (fun z _ => Far bco mk n1 a1 far_co NcoC G z)) as LOk.
  stp. stp. stp. callee (f_read F) m2 EV.
  assert (T1 : exists k1 k2 k3, (k1 = sh (2 + 3 * k) /\ k2 = sh (2 + (3 * k + 1)) /\ k3 = sh (2 + (3 * k + 2))) /\ 0 <= k1 < nv /\ 0 <= k2 < nv /\ 0 <= k3 < nv /\ Mem.load Mint16signed mk B (d + 4 + 6 * k) = Some (Vint (Int.repr k1))
     /\ Mem.load Mint16signed mk B (d + 4 + 6 * k + 2) = Some (Vint (Int.repr k2)) /\ Mem.load Mint16signed mk B (d + 4 + 6 * k + 4) = Some (Vint (Int.repr k3))).
  { exists (sh (2 + 3 * k)), (sh (2 + (3 * k + 1))), (sh (2 + (3 * k + 2))).
    split; [ split; [ reflexivity | split; reflexivity ] | ].
    split; [ apply Shi; lia | split; [ apply Shi; lia | split; [ apply Shi; lia | ] ] ].
    replace (d + 4 + 6 * k + 2) with (d + 2 * (2 + (3 * k + 1))) by lia. replace (d + 4 + 6 * k + 4) with (d + 2 * (2 + (3 * k + 2))) by lia.
    replace (d + 4 + 6 * k) with (d + 2 * (2 + 3 * k)) by lia.
    split; [ | split ]; apply DTk; lia. }
  assert (HUk : forall i x y z, 0 <= i < nv -> s16 x -> s16 y -> s16 z -> vat mk V i x y z -> U i x y z).
  { intros i x y z Hi0 Sx Sy Sz VA. apply (HU i x y z Hi0 Sx Sy Sz). refine (vat_back _ _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ G) _ _ VA).
    - destruct (VT' i 0 Hi0 ltac:(lia)) as (? & Q & _). exact (load_valid _ _ _ _ _ Q).
    - intros q. exact (Far V mk n1 a1 far_V (proj1 (proj2 NVP)) G q). }
  destruct T1 as (k1 & k2 & k3 & Ek3 & K1 & K2 & K3 & T1 & T2 & T3).
  pose proof (read_full ge Hcenv P no so LY bsp bsa Ssp Ssa Gl (f_surf F) Hsq Hsv mk _ m2 _ V C B (d + 4 + 6 * k) k1 k2 k3 nv c a1 ltac:(unfold OW.SP_CAP; lia) Hnv Hc Hr
    ltac:(lia) ltac:(lia) K1 K2 K3 LCk T1 T2 T3 VTk (l_sp _ _ _ Ls) (l_sa _ _ _ Ls) EV) as EF.
  apply (read_run ge Hcenv P no so LY bsp bsa Ssp Ssa Gl (f_surf F) Hsq Hsv mk _ m2 _ V C B (d + 4 + 6 * k) k1 k2 k3 nv c a1) in EV;
    [ | unfold OW.SP_CAP; lia | exact Hnv | exact Hc | exact Hr | lia | lia | exact K1 | exact K2 | exact K3 | exact LCk | exact T1 | exact T2 | exact T3 | exact VTk
      | exact (l_sp _ _ _ Ls) | exact (l_sa _ _ _ Ls) ].
  stp.
  apply wp_mid with (R := fun o L mq => o = Out_normal /\ (exists n2 a2, a2 <= a1 + 1 /\ grew none mk mq n1 n2 a1 a2 obj c /\ addsP (TU c nt sh) mk mq a1 a2) /\ lsub (KF nt k) L).
  { pose proof (ad_sep _ _ _ _ _ AD) as SPk. destruct EV as [(-> & ->) | (-> & Lsa2 & Ch & SV)].
    - stp. change (negb (Int.eq (Int.repr 0) (Int.repr 0))) with false. cbn [negb]. stp.
      split; [ reflexivity | split; [ exists n1, a1; split; [ lia | split; [ exact (grew_refl _ _ _ _ _ _ Ls) | exact (quiet_adds _ none mk mk n1 a1 none_apart Ls (fr_refl _ _) SPk) ] ] | unfold KF, KO; cbn [app]; known ] ].
    - destruct EF as [(EF & _) | (_ & _ & tr & V1 & V2 & V3 & Nt & TR)]; [ discriminate EF | ].
      assert (HT : TU c nt sh tr).
      { split; [ exact Nt | ]. exists k. destruct Ek3 as (<- & <- & <-). destruct (nears_s16 c tr Hc Hr Nt) as ((S1' & S2' & S3') & (S4' & S5' & S6') & (S7' & S8' & S9')).
        split; [ lia | split; [ exact (HUk _ _ _ _ K1 S1' S2' S3' V1) | split; [ exact (HUk _ _ _ _ K2 S4' S5' S6' V2) | exact (HUk _ _ _ _ K3 S7' S8' S9' V3) ] ] ]. }
      clear V1 V2 V3 HUk Ek3. pose proof (t_fl _ _ _ _ _ _ TR) as Lfl.
      destruct TR as [R1' R2' R3' R4' R5' R6' R7' R8' R9' R10' R11' R12' R13' (l & h & L6 & L8 & Rlh) _ L40]. unfold wd in *.
      pose proof (lay no so LY) as Hl. unfold obj in *. assert (F5 : fr (fun b z => rng bsa 0 4 b z \/ rng P (S0 + 48 * a1) 48 b z \/ none b z) mk m2).
      { eapply fr_chain; [ exact Ch | ]. intros ? ? ? ? i [(-> & -> & -> & _) | (-> & I1 & I2)] Hi; [ left | right; left ]; (split; [ reflexivity | cbn [size_chunk] in Hi; lia ]). }
      assert (LO2 : Mem.load Mint32 m2 bco 0 = Some (Vptr Ob oo)).
      { apply (fr_keep _ _ _ _ _ _ _ F5 LOk). destruct far_co as (Q1 & _ & Q2 & _). intros z _ [(E & _) | [(E & _) | []]]; congruence. }
      clear LOk T1 T2 T3 Ch LCk. destruct SV as (x1 & x2 & x3 & z1 & z2 & z3 & X1 & X2 & X3 & Z1 & Z2 & Z3 & R1 & R2 & R3 & R4 & R5 & R6 & ny & Ly & Fy).
      assert (Nab : bsa <> P) by exact (Gl _ _ Ssa).
      stp. stp. stp. stp. gl. evs. lds. stp. split; [ reflexivity | ]. evs. stov.
      stp. stp. split; [ reflexivity | ]. evs. stoh. stp. stp. stp. split; [ reflexivity | ]. evs. stoh.
      stp. stp. stp. lds. stp. split; [ reflexivity | ]. evs.
      replace (Int.sign_ext 8 (Int.or Int.zero (Int.repr 1))) with (Int.repr 1) by (apply Int.same_if_eq; vm_compute; reflexivity).
      let S := fresh "S" in intros mfl S; ofs S; mv S; pose proof (Mem.load_store_same _ _ _ _ _ _ S) as Kfl; cbn [Val.load_result] in Kfl;
      replace (Int.sign_ext 8 (Int.repr 1)) with (Int.repr 1) in Kfl by (apply Int.same_if_eq; vm_compute; reflexivity); evs. stp. stp. split; [ reflexivity | ]. evs. anyv. stou. stp. callee (f_add F) m3 EV2.
      match type of EV2 with eval_funcall _ _ ?x _ _ _ _ _ => rename x into mq end.
      assert (F6 : fr (fun b z => rng bsa 0 4 b z \/ rng P (Ptrofs.unsigned so + 48 * a1) 48 b z \/ none b z) mk mq).
      { eapply fr_trans; [ exact F5 | ]. repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end.
        frs; right; left; (split; [ reflexivity | lia ]). }
      assert (AA : addsP (TU c nt sh) mk m3 a1 (a1 + 1)).
      { eapply (surf_add none mk mq m3 _ _ n1 a1 c tr (TU c nt sh) none_apart ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Hc 0 ltac:(lia)) (Hc 2 ltac:(lia)) Hr Ls F6 SPk HT Nt);
          [ | exact EV2 | kept ].
        constructor; unfold wd; unfold fl8; cbv iota; try kk; [ exact R13' | ].
        exists l, h. split; [ kk | split; [ kk | exact Rlh ] ]. }
      repeat match goal with K : Mem.load _ _ _ _ = Some ?v |- _ => lazymatch v with context [tr] => clear K | context [l] => clear K | context [h] => clear K end end.
      clear R13' Rlh HT Nt.
      assert (G2 : exists n2, grew none mk m3 n1 n2 a1 (a1 + 1) (Vptr Ob oo) c).
      { eapply (surf_step none mk mq m3 _ _ n1 a1 c (Vptr Ob oo) none_apart ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Hc 0 ltac:(lia)) (Hc 2 ltac:(lia)) Hr Ls F6);
          [ kept | exists x1, x2, x3, z1, z2, z3; repeat (split; [ first [ kept | assumption ] | ]); exists ny; (split; [ kept | exact Fy ]) | kept | exact EV2 ]. }
      destruct G2 as (n2 & G2).
      split; [ reflexivity | split; [ exists n2, (a1 + 1); split; [ lia | split; [ exact G2 | exact AA ] ] | unfold KF, KO; cbn [app]; known ] ]. }
  clear EV EF HUk Ek3 m2 T1 T2 T3 K1 K2 K3 k1 k2 k3 DTk VTk LOk.
  intros o Lx mq (-> & (n2 & a2 & Ha2 & G2 & AQ) & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb Lx. unfold KF, KO; cbn [app].
  pose proof (g_a _ _ _ _ _ _ _ _ _ G2) as Ga2. pose proof (g_n _ _ _ _ _ _ _ _ _ G2) as Gn2.
  assert (LCq : Mem.load Mint32 mq C 0 = Some (Vptr B (Ptrofs.repr (d + 4 + 6 * k)))).
  { apply (fr_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ G2) LCk). intros z _ [I | []]. exact (far_Fld _ _ _ _ _ _ far_C I). }
  (* the data pointer moves three halfwords on *)
  stp. stp. stp. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov. stp. rewrite add_repr.
  match goal with S : Mem.store _ mq C _ _ = Some ?x |- _ => rename x into me;
    assert (F7 : fr Xc mq me) by (eapply fr_store; [ exact S | intros i Hi; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]) end.
  exists (k + 1), n2, a2. split; [ lia | split; [ lia | split; [ | split; [ | split ] ] ] ].
  - apply (grew_trans Xc m mk me n n1 n2 a a1 a2 obj c Xc_apart); try lia; [ exact G | ].
    apply (grew_trans Xc mk mq me n1 n2 n2 a1 a2 a2 obj c Xc_apart); try lia.
    + eapply grew_X; [ | exact G2 ]. intros b z [].
    + apply (grew_quiet Xc mq me n2 a2 obj c); [ lia | exact Xc_apart | exact (g_st _ _ _ _ _ _ _ _ _ G2) | exact F7 ].
  - replace (d + 4 + 6 * (k + 1)) with (d + 4 + 6 * k + 2 * 3) by lia. assumption.
  - assert (Gq : grew Xc mq me n2 n2 a2 a2 obj c) by (apply (grew_quiet Xc mq me n2 a2 obj c); [ lia | exact Xc_apart | exact (g_st _ _ _ _ _ _ _ _ _ G2) | exact F7 ]).
    pose proof (quiet_adds (TU c nt sh) Xc mq me n2 a2 Xc_apart (g_st _ _ _ _ _ _ _ _ _ G2) F7 (ad_sep _ _ _ _ _ AQ)) as AE.
    refine (trans_adds (TU c nt sh) Xc m mq me n2 n2 a a2 a2 obj c Xc_apart _ _ _ _ _ (g_st _ _ _ _ _ _ _ _ _ G2) Gq _ AE); try lia.
    refine (trans_adds (TU c nt sh) none m mk mq n1 n2 a a1 a2 obj c none_apart _ _ _ _ _ Ls G2 AD AQ); lia.
  - unfold KF, KO; cbn [app]; known.
Qed.
End O.

Section L.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hsq : forall va m v m', calls ge SL._sqrtf va m v m' -> m' = m.
Hypothesis Hsv : forall x m v m', sqrt_in x = true -> calls ge SL._sqrtf [Vsingle x] m v m' -> v = Vsingle (Float32.sqrt x).



Variable P : block.
Variables no so : ptrofs.
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp bco : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Sco : Genv.find_symbol ge SL._gCurrentObject = Some bco.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variable lo : Z.
Hypothesis Hlo : 0 <= lo.
Hypothesis F : fns ge.
Hypothesis F2 : fns2 ge.

(* the running object: the slot at oo of the object pool *)
Variables (Ob : block) (oo : Z).
Hypothesis Sob : Genv.find_symbol ge object_list_processor._gObjectPool = Some Ob.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Section MESH.
(* its mesh l: nv vertices, nt triangles; its scale is at most s *)
Variables (B : block) (gB : ident) (l : list Z) (nv nt s : Z).
Hypothesis SB : Genv.find_symbol ge gB = Some B.
Hypothesis GB : forallb (fun g => negb (Pos.eqb gB g)) (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr) = true.
Hypothesis Hmb : mesh_b l nv nt s = true.
Hypothesis Hln : 5 + 3 * nv + 3 * nt <= Zlength l <= 1000000.
Hypothesis Hsz : 0 <= s <= 8 /\ 0 <= nv <= 200 /\ 0 <= nt.

Local Notation ent := (SurfLocm.ent ge P no so bnp bsp bna bsa bdp bco lo Ob oo B l nt s).
Local Notation Sq := (SurfLocm.Sq Ob oo).
Local Notation Sl := (SurfLocm.Sl Ob oo).
Local Notation Gr := (grew ge P no so bnp bsp bna bsa bdp lo).
Local Notation sepP := (sep1 ge P no bdp).
Local Notation addsP := (addsT ge P no so bdp).
Local Notation dist_run := (SurfLocm.dist_run ge Hcenv Hsq).
Local Notation f_rot := (f_rot ge). Local Notation f_bld := (f_bld ge). Local Notation f_scl := (f_scl ge).
Local Notation f_tov := (f_tov ge). Local Notation f_los := (f_los ge). Local Notation f_dist := (f_dist ge).
Lemma and3 : forall X Y Z0 : Prop, Y -> X /\ Z0 -> X /\ Y /\ Z0.
Proof. tauto. Qed.

Theorem load_ty : forall m t m' vr n a c, ent m n a c -> (OW.tsa ge m = false -> sepP m) ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr ->
  fr Sq m m' \/
  (OW.tsa ge m = false /\ exists n' a' Y, a' <= a + nt /\ Gr Sl m m' n n' a a' (Vptr Ob (Ptrofs.repr oo)) c /\ built Ob oo m' c /\ addsP (TU c (YU (shf l) nv s c Y) nt (fun i => shf l (2 + 3 * nv + i))) m m' a a').
Proof.
  intros m t m' vr n a c [GV LO LC DT (Hn1 & Hn2) (Ha1 & Ha2) (Hc & H4 & H5) EL] SPm H.
  destruct Hsz as (Hs & Hnv & Hnt). unfold OW.NP_CAP, OW.SP_CAP in *.
  (* the mesh, as facts *)
  assert (MB : shf l 1 = nv /\ shf l (2 + 3 * nv) = 0 /\ shf l (3 + 3 * nv) = nt /\ shf l (4 + 3 * nv + 3 * nt) = 65
     /\ vsmall (shf l) nv s /\ (forall q, 0 <= q < 3 * nt -> 0 <= shf l (4 + 3 * nv + q) < nv)).
  { pose proof Hmb as K. unfold mesh_b in K. cbv zeta in K. repeat rewrite andb_true_iff in K. destruct K as (((((K1 & K2) & K3) & K4) & K5) & K6).
    apply Z.eqb_eq in K1, K2, K3, K4. rewrite forallb_forall in K5, K6.
    split; [ exact K1 | split; [ exact K2 | split; [ exact K3 | split; [ exact K4 | split ] ] ] ].
    - intros i Hi. unfold vs1. apply Z.leb_le. exact (K5 i (upto_in _ _ Hi)).
    - intros q Hq. pose proof (K6 q (upto_in _ _ Hq)) as K. cbv beta in K. apply andb_prop in K as (KA & KB). apply Z.leb_le in KA. apply Z.ltb_lt in KB. lia. }
  destruct MB as (M1 & M2 & M3 & M4 & M5 & M6). revert DT M1 M2 M3 M4 M5 M6. generalize (shf l) as sh. generalize dependent (Zlength l). intros len Hln' sh DT M1 M2 M3 M4 M5 M6.
  (* the numbers, once: lia is slow in the contexts below *)
  assert (P1 : 0 <= n) by lia. assert (P4 : a + nt <= OW.SP_CAP) by exact Ha2. assert (P5 : n + 4 * nt <= OW.NP_CAP) by exact Hn2.
  set (d := 2 * (2 + 3 * nv)). set (d2 := 2 * (4 + 3 * nv + 3 * nt)).
  assert (P9 : 0 <= d) by (unfold d; lia). assert (P10 : d + 2 * (2 + 3 * nt) <= 4294967295) by (unfold d; lia).
  assert (P11 : 0 <= d <= Ptrofs.max_unsigned) by (change Ptrofs.max_unsigned with 4294967295; unfold d; lia).
  assert (P12 : 0 <= d2 <= Ptrofs.max_unsigned) by (change Ptrofs.max_unsigned with 4294967295; unfold d2; lia).
  assert (P13 : 0 <= 2 + 3 * nv < len) by lia. assert (P14 : 0 <= 4 + 3 * nv + 3 * nt < len) by lia.
  assert (P15 : d + 4 + 6 * nt = d2) by (unfold d, d2; lia).
  assert (DL : forall i, 0 <= i < 2 + 3 * nt -> 0 <= 2 + 3 * nv + i < len /\ 0 + 2 * (2 + 3 * nv + i) = d + 2 * i) by (intros i Hi; unfold d; lia).
  assert (P16 : sh (2 + 3 * nv + 0) = 0) by (replace (2 + 3 * nv + 0) with (2 + 3 * nv) by lia; exact M2).
  assert (P17 : sh (2 + 3 * nv + 1) - nt = 0) by (replace (2 + 3 * nv + 1) with (3 + 3 * nv) by lia; lia).
  assert (P18 : forall q, 0 <= q < 3 * nt -> 0 <= sh (2 + 3 * nv + (2 + q)) < nv)
    by (intros q Hq; replace (2 + 3 * nv + (2 + q)) with (4 + 3 * nv + q) by lia; exact (M6 q Hq)).
  assert (P19 : forall n1 a1, a <= a1 -> a1 <= a + nt -> n <= n1 <= n + 4 * (a1 - a) -> a1 <= 2300 /\ n1 <= 7000 /\ lo <= n1) by (intros; lia).
  assert (P20 : 2 + 3 * nv <= len) by lia. assert (P21 : 0 + 2 * len <= 4294967295) by lia.
  clear Hln' Hn2 Ha2.
  (* the blocks *)
  assert (NBg : forall g, In g (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr) -> Pos.eqb gB g = false).
  { intros g Ig. pose proof (proj1 (forallb_forall _ _) GB g Ig) as K. cbv beta in K. apply negb_true_iff in K. exact K. }
  assert (Bn : forall g b, In g (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr) -> Genv.find_symbol ge g = Some b -> B <> b)
    by (intros g b Ig E; exact (ne_sym ge _ _ _ _ SB E (NBg g Ig))).
  assert (ObP : Ob <> P) by exact (Gl _ _ Sob). assert (BP : B <> P) by exact (Gl _ _ SB).
  assert (BO : B <> Ob) by (apply (Bn _ _ (or_introl eq_refl) Sob)).
  assert (Obl : forall g, In g ldr -> Genv.find_symbol ge g <> Some Ob).
  { intros g Ig E. assert (K : forallb (fun g => negb (Pos.eqb object_list_processor._gObjectPool g)) ldr = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in K. specialize (K g Ig). apply negb_true_iff in K. exact (ne_sym ge _ _ _ _ Sob E K eq_refl). }
  assert (coO : bco <> Ob) by exact (ne_sym ge _ _ _ _ Sco Sob eq_refl).
  pose proof (GV _ _ Sob) as VO. pose proof (GV _ _ SB) as VB. pose proof (GV _ _ Sco) as Vco.
  (* inv would substitute nv and nt *)
  assert (M1' : sh 1 - nv = 0) by lia. assert (M3' : sh (3 + 3 * nv) - nt = 0) by lia. clear M1 M3.
  fstartv SL.f_load_object_collision_model.
  assert (M1 : sh 1 = nv) by lia. assert (M3 : sh (3 + 3 * nv) = nt) by lia. clear M1' M3'.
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
  assert (VVc : Mem.valid_block mc V) by (eapply Mem.valid_block_alloc; eassumption).
  (* the locals *)
  set (Lc := fun (b : block) (_ : Z) => b = Bf \/ b = V \/ b = C).
  assert (Lcn : forall b z, Mem.valid_block m b -> ~ Lc b z) by (intros b z Vv [-> | [-> | ->]]; auto).
  set (Bq := fun b z => Lc b z \/ Sq b z). set (BX := fun b z => Lc b z \/ Sl b z).
  assert (BqX : forall b z, Bq b z -> BX b z) by (intros b z [I | I]; [ left; exact I | right; left; exact I ]).
  assert (ApX0 : Mem.valid_block m P -> apart ge P BX).
  { intros VP b z [I | [[(-> & _) | (-> & _)] | [(-> & _) | (-> & _)]]]; try exact (conj ObP Obl).
    split; [ intros ->; exact (Lcn _ z VP I) | intros g _ E; exact (Lcn _ z (GV _ _ E) I) ]. }
  assert (F0 : fr Bq m mc).
  { eapply fr_trans; [ eapply fr_alloc; exact Al1 | eapply fr_trans; [ eapply fr_alloc; exact Al2 | eapply fr_alloc; exact Al3 ] ]. }
  clear Al1 Al2 Al3 Va Vb NV0 NC0 VVb ma mb Nf.
  assert (Nq : forall b z, Mem.valid_block m b -> b <> Ob -> ~ Bq b z).
  { intros b z Vv Ne [I | [(E & _) | (E & _)]]; [ exact (Lcn _ _ Vv I) | exact (Ne E) | exact (Ne E) ]. }
  assert (NqO : forall z, z <> oo + 2 -> z <> oo + 3 -> ~ (oo + 412 <= z < oo + 416) -> ~ Bq Ob z).
  { intros z Z1 Z2 Z3 [I | [(_ & E) | (_ & E)]]; [ exact (Lcn _ _ VO I) | lia | lia ]. }
  (* the data pointer *)
  set (obj := Vptr Ob (Ptrofs.repr oo)) in *.
  assert (LO0 : Mem.load Mint32 mc bco 0 = Some (Vptr Ob (Ptrofs.repr oo))) by (exact (fr_keep _ _ _ _ _ _ _ F0 LO (fun i _ => Nq bco i Vco coO))).
  assert (LC0 : Mem.load Mint32 mc Ob (oo + 536) = Some (Vptr B (Ptrofs.repr 0))).
  { apply (fr_keep _ _ _ _ _ _ _ F0 LC). cbn [size_chunk]. intros i Hi. apply NqO; lia. }
  assert (NcoC : bco <> C) by (intros E; rewrite E in Vco; exact (NC Vco)).
  assert (NOC : Ob <> C) by (intros E; rewrite E in VO; exact (NC VO)).
  assert (NBC : B <> C) by (intros E; rewrite E in VB; exact (NC VB)).
  assert (NOV : Ob <> V) by (intros E; rewrite E in VO; exact (NV VO)).
  assert (NBV : B <> V) by (intros E; rewrite E in VB; exact (NV VB)).
  assert (NcoV : bco <> V) by (intros E; rewrite E in Vco; exact (NV Vco)).
  (* the state up to the load *)
  set (St := fun mm => fr Bq m mm /\ Mem.valid_block mm V /\ Mem.load Mint32 mm C 0 = Some (Vptr B (Ptrofs.repr 0))).
  assert (StO : forall mm, St mm -> Mem.load Mint32 mm bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
  { intros mm (Fm & _). exact (fr_keep _ _ _ _ _ _ _ Fm LO (fun i _ => Nq bco i Vco coO)). }
  stp. stp. stp. gl. evs. lds. stp. stp. lds. stp. split; [ reflexivity | ]. evs. stov.
  match goal with S : Mem.store _ mc C 0 _ = Some ?x |- _ => rename x into m1;
    assert (S1 : St m1) by (split; [ eapply fr_trans; [ exact F0 | eapply fr_store; [ exact S | intros i _; left; right; right; reflexivity ] ]
      | split; [ eapply Mem.store_valid_block_1; eassumption | assumption ] ]); clear S end.
  repeat match goal with K : Mem.load _ m1 _ _ = _ |- _ => clear K end. clear F0 VVc.
  forget. stp. stp. sany. sany. stp. stp. sany. sany. forget.
  (* the distance to Mario *)
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m1).
  { stp. sany. stp. sany. stp. anyvs. apply cond_any; [ | stp; split; reflexivity ].
    stp. stp. sany. stp. sany. stp. anyvs. callee (f_dist F2) mx EV. apply dist_run in EV as ->. sany. split; reflexivity. }
  intros o Lx mm (-> & ->). forget. clear Lx.
  (* the drawing distance *)
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ St mm).
  { pose proof (StO _ S1) as LO1. stp. sany. stp. sany. stp. anyvs. apply cond_any; [ | stp; split; [ reflexivity | exact S1 ] ].
    stp. stp. gl. evs. lds. stp. sany. stp. sany. stp. split; [ reflexivity | ]. evs. anyvs.
    intros m2 S. ofs S. split; [ reflexivity | ]. destruct S1 as (Fm & VVm & LCm). split; [ | split ].
    - eapply fr_trans; [ exact Fm | eapply fr_store; [ exact S | ] ]. cbn [size_chunk]. intros i Hi. right. left. split; [ reflexivity | lia ].
    - eapply Mem.store_valid_block_1; eassumption.
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact LCm | left; congruence ]. }
  clear S1 m1. intros o Lx m1 (-> & S1). forget. clear Lx.
  (* load, or not *)
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ (fr Bq m mm \/ (OW.tsa ge m = false /\ exists n' a' Y, a' <= a + nt /\ Gr BX m mm n n' a a' obj c /\ built Ob oo mm c /\ addsP (TU c (YU sh nv s c Y) nt (fun i => sh (2 + 3 * nv + i))) m mm a a'))).
  { apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m1 /\ (OW.tsa ge m = true -> lsub [(SL._t'3, Vint (Int.repr 0))] L)).
    { destruct (OW.tsa ge m) eqn:TS.
      - unfold OW.tsa in TS. change surface_load._gTimeStopState with SL._gTimeStopState in TS.
        destruct (Genv.find_symbol ge SL._gTimeStopState) as [bts|] eqn:Sts; [ | discriminate TS ].
        destruct (Mem.load Mint32 m bts 0) as [[| x | | | | ]|] eqn:Lts; try discriminate TS. apply negb_true_iff in TS.
        assert (NtO : bts <> Ob) by exact (ne_sym ge _ _ _ _ Sts Sob eq_refl).
        pose proof (fr_keep _ _ _ _ _ _ _ (proj1 S1) Lts (fun i _ => Nq bts i (GV _ _ Sts) NtO)) as Lt1.
        stp. stp. stp. gl. evs. lds. stp.
        intros v6 E6. change (Some (Vint (Int.repr 64)) = Some v6) in E6. injection E6 as <-.
        intros v7 E7. change (Some (Vint (Int.and x (Int.repr 64))) = Some v7) in E7. injection E7 as <-.
        intros v8 E8. change (Some (Val.of_bool (negb (negb (Int.eq (Int.and x (Int.repr 64)) Int.zero)))) = Some v8) in E8. rewrite TS in E8. change (Some (Vint Int.zero) = Some v8) in E8. injection E8 as <-.
        evs. stp. stp. stp. split; [ reflexivity | split; [ reflexivity | intros _; known ] ].
      - assert (Tr : forall L : lenv, false = true -> lsub [(SL._t'3, Vint (Int.repr 0))] L) by discriminate.
        stp. stp. sany. stp. anyvs. apply cond_any; sany; forget; (stp; intros vc; apply cond_any; [ stp; sany; stp; sany; sany | sany ]); auto. }
    intros o Lx mm (-> & -> & Tz). destruct (OW.tsa ge m) eqn:TS.
    { apply (wp_weak _ _ _ _ _ _ _ (Tz eq_refl)). stp. stp. split; [ reflexivity | left; exact (proj1 S1) ]. }
    clear Tz. forget. clear Lx. destruct (EL eq_refl) as (LS & SC & XF & Sn). pose proof (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ LS) as VP. pose proof (ApX0 VP) as ApX. stp. intros v3. apply cond_any; [ | stp; split; [ reflexivity | left; exact (proj1 S1) ] ].
    destruct S1 as (Fm & VVm & LCm).
    pose proof (fr_keep _ _ _ _ _ _ _ Fm LO (fun i _ => Nq bco i Vco coO)) as LO1.
    pose proof (dat_keep _ _ _ _ _ _ _ Fm (fun z _ => Nq B z VB BO) DT) as DT1.
    assert (SC1 : scales Ob oo m1 s) by (apply (scales_keep _ _ _ _ _ _ Fm); [ intros z Hz; apply NqO; lia | exact SC ]).
    assert (XF1 : xf_ok Ob oo m1 c) by (apply (xf_keep _ _ _ _ _ _ Fm); [ intros z Hz; apply NqO; lia | exact XF ]).
    assert (SinO : forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> Ob) by (intros b E; exact (ne_sym ge _ _ _ _ E Sob eq_refl)).
    assert (Sn1 : sine_ok ge m1) by (apply (sine_keep _ _ _ _ Fm); [ intros b z E; exact (Nq b z (GV _ _ E) (SinO b E)) | exact Sn ]).
    stp. stp. stp. lv. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov.
    match goal with S : Mem.store _ m1 C 0 _ = Some ?x |- _ => rename x into m2; rename S into S2 end.
    match goal with K : Mem.load Mint32 m2 C 0 = Some (Vptr B (Ptrofs.repr ?x)) |- _ => replace x with 2 in K by reflexivity; rename K into LC2 end.
    assert (Fc : fr (rng C 0 4) m1 m2) by (eapply fr_store; [ exact S2 | intros i Hi; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]).
    assert (Nc : forall b z, b <> C -> ~ rng C 0 4 b z) by (intros b z Ne (E & _); exact (Ne E)).
    match goal with K : Mem.load Mint32 m2 bco 0 = _ |- _ => rename K into LO2 end.
    pose proof (dat_keep _ _ _ _ _ _ _ Fc (fun z _ => Nc B z NBC) DT1) as DT2.
    pose proof (scales_keep _ _ _ _ _ _ Fc (fun z _ => Nc Ob z NOC) SC1) as SC2.
    pose proof (xf_keep _ _ _ _ _ _ Fc (fun z _ => Nc Ob z NOC) XF1) as XF2.
    assert (SinL : forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> V /\ b <> C)
      by (intros b E; pose proof (GV _ _ E) as Vs; split; intros ->; auto).
    assert (Sn2 : sine_ok ge m2) by (apply (sine_keep _ _ _ _ Fc); [ intros b z E; exact (Nc b z (proj2 (SinL b E))) | exact Sn1 ]).
    pose proof (fr_valid _ _ _ _ Fc VVm) as VV2.
    repeat match goal with K : Mem.load _ m2 _ _ = _ |- _ => first [ constr_eq K LO2; fail 1 | constr_eq K LC2; fail 1 | clear K ] end.
    clear S2. forget. stp. stp. lv. lv. pcast. callee (f_tov F2) mt EV.
    apply (transform_run ge Hcenv Ob oo Hoo SinO (f_rot F2) (f_bld F2) (f_scl F2) bco Sco coO m2 _ mt _ V C B 0 len sh nv s c) in EV as (F3 & LC3 & VT & BT & (Y & SY & HY) & (gt & VBs));
      [ | exact Hs | exact Hnv | exact Hc | exact H4 | exact H5 | exact P20 | exact M1 | discriminate | exact P21 | exact M5 | congruence | congruence | exact BO | exact NBV | exact NBC | exact VC | exact NcoV | exact NcoC
        | exact SinL | exact DT2 | exact LC2 | exact LO2 | exact SC2 | exact XF2 | exact Sn2 | exact VV2 ].
    set (U := YU sh nv s c (Y, gt)).
    assert (HUt : forall i x y z, 0 <= i < nv -> s16 x -> s16 y -> s16 z -> vat mt V i x y z -> U i x y z).
    { intros i x y z Hi0 Sx' Sy' Sz' (Lx & Ly & Lz).
      assert (Ry : forall p q, Int.repr p = Int.repr q -> s16 p -> s16 q -> p = q) by (intros p q E Sp Sq; apply (f_equal Int.signed) in E; unfold s16 in *; rewrite !Int.signed_repr in E by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); exact E).
      unfold U, YU. split; [ intros Q FL; pose proof (HY Q FL i Hi0) as LY1; assert (EY : Int.repr y = Int.repr Y) by congruence; exact (Ry _ _ EY Sy' SY) | ].
      destruct (VBs i Hi0) as (x' & y' & z' & Lx' & Ly' & Lz' & Sx2 & Sy2 & Sz2 & Q).
      replace (6 * i + 2 * 0) with (6 * i) in Lx by lia. replace (6 * i + 2 * 1) with (6 * i + 2) in Ly by lia. replace (6 * i + 2 * 2) with (6 * i + 4) in Lz by lia.
      assert (Ex : Int.repr x = Int.repr x') by congruence. assert (Ey : Int.repr y = Int.repr y') by congruence. assert (Ez : Int.repr z = Int.repr z') by congruence.
      rewrite (Ry _ _ Ex Sx' Sx2), (Ry _ _ Ey Sy' Sy2), (Ry _ _ Ez Sz' Sz2). exact Q. }
    assert (F4 : fr BX m mt).
    { eapply fr_trans; [ eapply fr_impl; [ intros b z _; exact (BqX b z) | exact Fm ] | ].
      eapply fr_trans; [ eapply fr_impl; [ | exact Fc ]; intros b z _ (-> & _); left; right; right; reflexivity | ].
      eapply fr_impl; [ | exact F3 ]. intros b z _ [(-> & _) | [(-> & _) | I]]; [ left; right; left; reflexivity | left; right; right; reflexivity | right; right; exact I ]. }
    pose proof (quiet_adds ge P no so LY bnp bsp bna bsa bdp lo (TU c U nt (fun i => sh (2 + 3 * nv + i))) BX m mt n a ApX LS F4 (SPm eq_refl)) as At.
    assert (Nt : forall b z, b <> V -> b <> C -> b <> Ob -> ~ Ftov Ob oo V C nv b z)
      by (intros b z N1 N2 N3 [(E & _) | [(E & _) | [(E & _) | (E & _)]]]; auto).
    pose proof (fr_keep _ _ _ _ _ _ _ F3 LO2 (fun i _ => Nt bco i NcoV NcoC coO)) as LOt.
    pose proof (dat_keep _ _ _ _ _ _ _ F3 (fun z _ => Nt B z NBV NBC BO) DT2) as DTt.
    assert (Hn0 : lo <= n) by lia.
    pose proof (grew_quiet ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp lo BX m mt n a obj c Hn0 ApX LS F4) as Gt.
    clear Fm VVm DT1 SC1 XF1 Sn1 Fc Nc LO2 DT2 SC2 XF2 Sn2 VV2 LC2 F3 F4 m1 m2.
    pose proof (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gt) as Lt.
    assert (NCP : C <> P /\ forall g, Genv.find_symbol ge g <> Some C) by (split; [ congruence | intros g E; exact (NC (GV _ _ E)) ]).
    assert (NVP : V <> P /\ V <> C /\ forall g, Genv.find_symbol ge g <> Some V) by (split; [ congruence | split; [ exact VC | intros g E; exact (NV (GV _ _ E)) ] ]).
    assert (Inl : forall g, In g ldr -> In g (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr)) by (intros g Ig; right; right; exact Ig).
    assert (NBP : B <> P /\ B <> C /\ B <> bna /\ B <> bsa /\ B <> bdp).
    { split; [ exact BP | split; [ exact NBC | split; [ | split ] ] ].
      - apply (Bn SL._gSurfaceNodesAllocated); [ apply Inl; inl | exact Sna ].
      - apply (Bn SL._gSurfacesAllocated); [ apply Inl; inl | exact Ssa ].
      - apply (Bn SL._gDynamicSurfacePartition); [ apply Inl, ldr_part; cbn; auto | exact Sdp ]. }
    apply wp_loop with (I := fun _ mm => mm = mt \/ exists n' a', a' <= a + nt /\ Gr BX m mm n n' a a' obj c
       /\ Mem.load Mint32 mm C 0 = Some (Vptr B (Ptrofs.repr d2)) /\ dat mm B 0 len sh /\ built Ob oo mm c /\ addsP (TU c U nt (fun i => sh (2 + 3 * nv + i))) m mm a a').
    { left. reflexivity. }
    intros Lx mm I. forget. clear Lx. destruct I as [-> | (n' & a' & Ha' & G' & LC' & DT' & BT' & AD')].
    - destruct (DTt (2 + 3 * nv) P13) as (LT & _). rewrite M2 in LT. change (0 + 2 * (2 + 3 * nv)) with d in LT, LC3.
      stp. stp. stp. lv. intros v12 E12. change (Mem.load Mint32 mt C 0 = Some v12) in E12. rewrite LC3 in E12. injection E12 as <-. evs.
      stp. stp. intros v13 E13. rewrite (Ptrofs.unsigned_repr d P11), LT in E13. injection E13 as <-. evs.
      stp. change (negb (Int.eq (Int.repr 0) (Int.repr 65))) with true. evs. stp. stp. lv. lv. pcast. callee (f_los F2) mu EV.
      assert (DTs : dat mt B d (2 + 3 * nt) (fun i => sh (2 + 3 * nv + i))).
      { intros i Hi. destruct (DL i Hi) as (I1 & I2). rewrite <- I2. exact (DTt _ I1). }
      apply (surfaces_ty ge Hcenv P no so LY bnp bsp bna bsa bdp bco Snp Ssp Sna Ssa Sdp Sco Gl lo Hlo F Hsq Hsv V C B NCP NVP NBP U
               mt _ mu _ n a d nt nv (fun i => sh (2 + 3 * nv + i)) c Ob (Ptrofs.repr oo)
               P1 Hn1 Ha1 P4 P5 Hnt Hnv Hc (xf_r _ _ _ _ XF) P9 P10 P16 (proj1 (Z.sub_move_0_r _ _) P17) P18 Lt DTs VT LC3 LOt) in EV as (n1 & a1 & Ha' & G1 & LC1 & A1); [ | exact (adT_sep _ _ _ _ _ _ _ _ _ _ At) | exact HUt ].
      stp. right. exists n1, a1. split; [ exact Ha' | split; [ | split; [ | split; [ | split ] ] ] ].
      + pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1) as Gn1. pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1) as Ga1.
        destruct (P19 _ _ Ga1 Ha' Gn1) as (Q1 & Q2 & _).
        apply (grew_trans ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo BX m mt mu n n n1 a a a1 obj c ApX P1 Hn1 Ha1 Q1 Q2 Gt).
        eapply grew_X; [ | exact G1 ]. intros b z (-> & _). left; right; right; reflexivity.
      + rewrite <- P15. exact LC1.
      + apply (dat_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1)); [ | exact DTt ].
        intros z _ [I | (E & _)]; [ | exact (NBC E) ].
        destruct NBP as (Q1 & _ & Q2 & Q3 & Q4). revert I. apply far_Fld. exact (conj Q1 (conj Q2 (conj Q3 Q4))).
      + eapply built_keep; [ exact (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1) | | exact BT ].
        intros z _ [I | (E & _)]; [ | exact (NOC E) ].
        assert (Q4 : Ob <> bdp) by exact (ne_sym ge _ _ _ _ Sob Sdp eq_refl). assert (Q2 : Ob <> bna) by exact (ne_sym ge _ _ _ _ Sob Sna eq_refl).
        assert (Q3 : Ob <> bsa) by exact (ne_sym ge _ _ _ _ Sob Ssa eq_refl). revert I. apply far_Fld. exact (conj ObP (conj Q2 (conj Q3 Q4))).
      + pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1) as Gn1. pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1) as Ga1.
        destruct (P19 _ _ Ga1 Ha' Gn1) as (Q1 & Q2 & _).
        exact (trans_adds ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo _ (Xc C) m mt mu n n1 a a a1 obj c (Xc_apart ge P C NCP) P1 Hn1 (conj Ha1 (Z.le_refl a)) Ga1 Q2 Lt G1 At A1).
    - destruct (DT' (4 + 3 * nv + 3 * nt) P14) as (LT & _). rewrite M4 in LT. change (0 + 2 * (4 + 3 * nv + 3 * nt)) with d2 in LT.
      stp. stp. stp. lv. intros v12 E12. change (Mem.load Mint32 mm C 0 = Some v12) in E12. rewrite LC' in E12. injection E12 as <-. evs.
      stp. stp. intros v13 E13. rewrite (Ptrofs.unsigned_repr d2 P12), LT in E13. injection E13 as <-. evs.
      stp. change (negb (Int.eq (Int.repr 65) (Int.repr 65))) with false. evs. stp.
      split; [ reflexivity | right; split; [ reflexivity | exists n', a', (Y, gt); exact (conj Ha' (conj G' (conj BT' AD'))) ] ]. }
  clear S1 m1. intros o Lx mm (-> & Hd). forget. clear Lx.
  (* the visibility flag *)
  assert (LOe : Mem.load Mint32 mm bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
  { destruct Hd as [Fm | (_ & n' & a' & _ & _ & G' & _)]; [ exact (fr_keep _ _ _ _ _ _ _ Fm LO (fun i _ => Nq bco i Vco coO)) | ].
    apply (fr_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G') LO). intros z _ [I | [I | [I | I]]].
    - revert I. apply far_Fld. exact (far_co ge P bna bsa bdp bco Sna Ssa Sdp Sco Gl).
    - exact (Lcn _ _ Vco I).
    - exact (Nq bco z Vco coO (or_intror I)).
    - destruct I as [(E & _) | (E & _)]; exact (coO E). }
  apply wp_impl with (Q := fun o (_ : lenv) mz => o = Out_normal /\ fr Sq mm mz).
  { stp. sany. stp. sany. stp. anyvs. apply cond_any;
      (stp; stp; gl; evs; lds; stp; sany; stp; sany; stp; split; [ reflexivity | ]; evs; anyvs;
       let S := fresh "S" in intros mz S; ofs S; split; [ reflexivity | ]; eapply fr_store; [ exact S | ]; cbn [size_chunk]; intros i Hi; right; split; [ reflexivity | lia ]). }
  intros o Lx mz (-> & Fz). unfold Post; evs. intros mf Hf. apply fr_frees in Hf.
  assert (Fl2 : fr Lc mz mf) by (eapply fr_impl; [ | exact Hf ]; intros b z _ I; unfold Lc; inb I; subst b; tauto).
  destruct Hd as [Fm | (Ts & n' & a' & Y & Ha' & G' & BT' & AD')].
  - left. apply fr_new. eapply fr_trans; [ | eapply fr_trans ].
    + eapply fr_impl; [ | exact Fm ]. intros b z Vv [I | I]; [ destruct (Lcn b z Vv I) | left; exact I ].
    + eapply fr_impl; [ | exact Fz ]. intros b z _ I. left. exact I.
    + eapply fr_impl; [ | exact Fl2 ]. intros b z _ I. right. intros Vv. exact (Lcn b z Vv I).
  - destruct (EL Ts) as (LS & _). pose proof (ApX0 (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ LS)) as ApX.
    right. split; [ exact Ts | exists n', a', Y; split; [ exact Ha' | apply and3 ] ].
    1: { eapply built_keep; [ exact Fl2 | intros z _ I; exact (Lcn Ob z VO I) | ].
         eapply built_keep; [ exact Fz | | exact BT' ]. intros z Hz [(_ & Q) | (_ & Q)]; lia. }
    pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G') as Gn1. pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G') as Ga1.
    pose proof (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G') as Ls1. destruct (P19 _ _ Ga1 Ha' Gn1) as (Q1 & Q2 & Hn3).
    assert (Fe : fr BX mm mf).
    { eapply fr_trans; [ eapply fr_impl; [ | exact Fz ]; intros b z _ I; right; left; exact I | eapply fr_impl; [ | exact Fl2 ]; intros b z _ I; left; exact I ]. }
    pose proof (grew_quiet ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp lo BX mm mf n' a' obj c Hn3 ApX Ls1 Fe) as G2.
    assert (Hn4 : 0 <= n') by (clear - P1 Gn1 Ga1; lia). assert (Ha3 : 0 <= a <= a') by (clear - Ha1 Ga1; lia).
    pose proof (quiet_adds ge P no so LY bnp bsp bna bsa bdp lo (TU c (YU sh nv s c Y) nt (fun i => sh (2 + 3 * nv + i))) BX mm mf n' a' ApX Ls1 Fe (adT_sep _ _ _ _ _ _ _ _ _ _ AD')) as AE.
    pose proof (trans_adds ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo _ BX m mm mf n' n' a a' a' obj c ApX Hn4 Hn3 Ha3 (Z.le_refl a') Q2 Ls1 G2 AD' AE) as AF.
    split; [ | exact AF ].
    assert (G3 : Gr BX m mf n n' a a' obj c)
      by (apply (grew_trans ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo BX m mm mf n n' n' a a' a' obj c ApX P1 Hn1 Ha1 Q1 Q2 G' G2)).
    destruct G3 as [A1 A2 A3 A4 A5 A6]. constructor; try assumption.
    apply fr_new. eapply fr_impl; [ | exact A3 ]. intros b z Vv [I | [I | I]]; [ left; left; exact I | destruct (Lcn b z Vv I) | left; right; exact I ].
Qed.
End MESH.
End L.
