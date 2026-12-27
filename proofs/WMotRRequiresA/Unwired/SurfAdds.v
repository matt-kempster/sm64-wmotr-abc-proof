(* ======================================================================= *)
(* SurfAdds.v -- which lists load_object_surfaces puts its triangles on.      *)
(*   surfaces_adds   SurfObj.surfaces_run, and beside it SurfPut.adds: every  *)
(*              surface found on a list afterwards was there before or is a   *)
(*              new slot that holds a triangle of the mesh, its vertices taken *)
(*              from the vertex buffer (TU, for any property U of the buffer), *)
(*              on the list of its class and of a cell it spans; sep1 holds   *)
(*              again                                                        *)
(* The proof is surfaces_run's with this second fact in the invariant.        *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require memory.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLists SurfLeaves SurfAdd SurfFloat SurfXf SurfVerts SurfTov SurfRead SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WallProj SurfWhich SurfFull SurfPut.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.

(* the load is there word for word (conversion on the float normals does not end) *)
Ltac kk := match goal with K : Mem.load ?c ?m ?b ?z = Some ?v |- Mem.load ?c ?m ?b ?z = Some ?v => exact K end.
(* a triangle near c whose vertices are mesh vertices of one of the nt index triples *)
Definition TU (c : Z -> Z) (U : Z -> Z -> Z -> Z -> Prop) (nt : Z) (sh : Z -> Z) (t : vx) : Prop := nears c t /\ exists k, 0 <= k < nt
  /\ U (sh (2 + 3 * k)) (tx1 t) (ty1 t) (tz1 t) /\ U (sh (2 + (3 * k + 1))) (tx2 t) (ty2 t) (tz2 t) /\ U (sh (2 + (3 * k + 2))) (tx3 t) (ty3 t) (tz3 t).
Lemma nears_s16 : forall c t, (forall j, 0 <= j < 3 -> -20000 <= c j <= 20000) -> 1 <= c 3 <= 2 -> nears c t ->
  (s16 (tx1 t) /\ s16 (ty1 t) /\ s16 (tz1 t)) /\ (s16 (tx2 t) /\ s16 (ty2 t) /\ s16 (tz2 t)) /\ (s16 (tx3 t) /\ s16 (ty3 t) /\ s16 (tz3 t)).
Proof.
  intros c t Hc Hr N. pose proof (Hc 0 ltac:(lia)). pose proof (Hc 1 ltac:(lia)). pose proof (Hc 2 ltac:(lia)). unfold nears, near, s16 in *. lia.
Qed.
Lemma vat_back : forall F m m' V i x y z, fr F m m' -> Mem.valid_block m V -> (forall q, ~ F V q) -> vat m' V i x y z -> vat m V i x y z.
Proof.
  intros F m m' V i x y z H Vv N (A & B & C). unfold vat.
  rewrite <- (fr_load _ _ _ Mint16signed _ (6 * i + 2 * 0) H Vv (fun q _ => N q)), <- (fr_load _ _ _ Mint16signed _ (6 * i + 2 * 1) H Vv (fun q _ => N q)),
    <- (fr_load _ _ _ Mint16signed _ (6 * i + 2 * 2) H Vv (fun q _ => N q)). exact (conj A (conj B C)).
Qed.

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
Notation addsP := (adds ge P no so bdp).
Notation tri := (tri P so).
Notation far := (far P bna bsa bdp).
Notation f_node := (f_node ge). Notation f_cell := (f_cell ge). Notation f_min := (f_min ge). Notation f_max := (f_max ge). Notation f_low := (f_low ge).
Notation f_upp := (f_upp ge). Notation f_surf := (f_surf ge). Notation f_add := (f_add ge). Notation f_read := (f_read ge). Notation f_force := (f_force ge).
Notation f_nocam := (f_nocam ge). Notation f_seg := (f_seg ge).

Lemma same_fr : forall Q m m' n a, lst m n a -> fr Q m m' -> (forall id bp z, phead ge id bp -> ~ Q bp z) ->
  (forall z, N0 <= z < N0 + 56000 -> ~ Q P z) -> same_l ge P no m m'.
Proof.
  intros Q m m' n a L H N1 N2 id bp z hd' Hp L'. pose proof (lay0 no so LY) as Hl0.
  rewrite (fr_load _ _ _ _ _ _ H (l_vp _ _ _ _ _ _ _ _ _ _ _ _ _ L _ _ Hp) (fun i _ => N1 id bp i Hp)) in L'.
  destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L _ _ _ _ Hp L') as (ns & ss & K & _). split; [ exact L' | ]. exists ns, ss. split; [ exact K | ].
  apply (nl_ext P no m); [ exact K | ]. intros y I.
  destruct (proj1 (in_np_iff no Hl0 _) (nl_np _ _ _ _ _ _ K _ I)) as (k & Kk & ->).
  split; apply (fr_load _ _ _ _ _ _ H (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ L)); cbn [size_chunk]; intros i Hi; apply N2; lia.
Qed.
Lemma quiet_adds : forall Tv X m m' n a, apart X -> lst m n a -> fr X m m' -> sepP m -> addsP Tv m m' a a.
Proof.
  intros Tv X m m' n a AX L H S. apply adds_quiet; [ exact S | ]. apply (same_fr X m m' n a L H).
  - intros id bp z Hp I. exact (proj2 (AX _ _ I) _ (ldr_part _ (proj1 Hp)) (proj2 Hp)).
  - intros z _ I. exact (proj1 (AX _ _ I) eq_refl).
Qed.
Lemma trans_adds : forall Tv X m1 m2 m3 n2 n3 a1 a2 a3 obj c, apart X -> 0 <= n2 -> lo <= n2 -> 0 <= a1 <= a2 -> a2 <= a3 -> n3 <= 7000 -> lst m2 n2 a2 ->
  grew X m2 m3 n2 n3 a2 a3 obj c -> addsP Tv m1 m2 a1 a2 -> addsP Tv m2 m3 a2 a3 -> addsP Tv m1 m3 a1 a3.
Proof.
  intros Tv X m1 m2 m3 n2 n3 a1 a2 a3 obj c AX N1 N2 A1 A2 N3 L G. apply adds_trans; [ lia | ].
  intros i t f Hi. apply tri_same. intros ch d D1 D2. pose proof (lay no so LY) as Hl. pose proof (size_chunk_pos ch).
  pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as Gn.
  apply (fr_load _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ L)).
  intros z Hz [[(E & _) | [(E & _) | [(_ & I) | [(k & K & _ & I) | [(_ & I) | (E & _)]]]]] | I].
  - exact (Gl _ _ Sna (eq_sym E)).
  - exact (Gl _ _ Ssa (eq_sym E)).
  - lia.
  - lia.
  - lia.
  - exact (Gl _ _ Sdp (eq_sym E)).
  - exact (proj1 (AX _ _ I) eq_refl).
Qed.

(* SurfObj.surf_step's second fact *)
Lemma surf_add : forall X m mq m' t vr n a c tr (Tv : vx -> Prop), apart X -> 0 <= n -> lo <= n -> 0 <= a < 2300 -> n + 4 <= 7000 ->
  -20000 <= c 0 <= 20000 -> -20000 <= c 2 <= 20000 -> 1 <= c 3 <= 2 -> lst m n a ->
  fr (fun b z => rng bsa 0 4 b z \/ rng P (S0 + 48 * a) 48 b z \/ X b z) m mq -> sepP m -> Tv tr -> nears c tr -> tri mq a tr (fl8 false) ->
  eval_funcall function_entry2 ge mq (Internal SL.f_add_surface) [Vptr P (Ptrofs.repr (S0 + 48 * a)); Vint (Int.repr 1)] t m' vr ->
  addsP Tv m m' a (a + 1).
Proof.
  intros X m mq m' t vr n a c tr Tv AX H1 H2 H3 H4 C0 C2 Hr L H SP HT NR TR EV. pose proof (lay no so LY) as Hl.
  set (Q := fun b z => rng bsa 0 4 b z \/ rng P (S0 + 48 * a) 48 b z \/ X b z) in *.
  assert (Pne : forall id bp, phead ge id bp -> bp <> P /\ bp <> bna /\ bp <> bsa) by (exact (ph_ne ge P bna bsa Sna Ssa Gl)).
  assert (NQ1 : forall id bp z, phead ge id bp -> ~ Q bp z).
  { intros id bp z Hp [(E & _) | [(E & _) | I]]; [ exact (proj2 (proj2 (Pne _ _ Hp)) E) | exact (proj1 (Pne _ _ Hp) E) | exact (proj2 (AX _ _ I) _ (ldr_part _ (proj1 Hp)) (proj2 Hp)) ]. }
  assert (NQ2 : forall z, N0 <= z < N0 + 56000 -> ~ Q P z).
  { intros z Hz [(E & _) | [(_ & I) | I]]; [ exact (Gl _ _ Ssa (eq_sym E)) | lia | exact (proj1 (AX _ _ I) eq_refl) ]. }
  assert (NQ3 : forall g b z, In g ldr -> Genv.find_symbol ge g = Some b -> b <> bsa -> ~ Q b z).
  { intros g b z Ig E Nb [(E1 & _) | [(E1 & _) | I]]; [ exact (Nb E1) | exact (Gl _ _ E E1) | exact (proj2 (AX _ _ I) _ Ig E) ]. }
  pose proof (ne_sym ge _ _ _ _ Snp Ssa eq_refl) as D1. pose proof (ne_sym ge _ _ _ _ Sna Ssa eq_refl) as D3.
  pose proof (pgrow_quiet ge P no so LY bnp bsp bna bsa bdp lo Q m mq n a (fun _ => False) L H NQ1 NQ2) as Pg0.
  assert (Ok : part_ok ge P no so mq n 2300).
  { apply (pgrow_ok ge P no so m mq n n a 2300 (fun _ => False)); [ lia | lia | intros s [] | exact (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L) | exact Pg0 ]. }
  pose proof (pgrow_lo ge P no bdp Sdp m mq n n _ lo H2 (l_lo _ _ _ _ _ _ _ _ _ _ _ _ _ L) Pg0) as Lo2.
  assert (Inp : In SL._sSurfaceNodePool ldr) by (unfold ldr; cbn [app In]; tauto). assert (Ina : In SL._gSurfaceNodesAllocated ldr) by (unfold ldr; cbn [app In]; tauto).
  pose proof (fr_keep _ _ _ _ _ _ _ H (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L) (fun i _ => NQ3 _ _ i Inp Snp D1)) as Lnp.
  pose proof (fr_keep _ _ _ _ _ _ _ H (l_na _ _ _ _ _ _ _ _ _ _ _ _ _ L) (fun i _ => NQ3 _ _ i Ina Sna D3)) as Lna.
  pose proof (same_fr Q m mq n a L H NQ1 NQ2) as SM. pose proof (adds_quiet ge P no so bdp Tv m mq a SP SM) as A1.
  apply (adds_trans ge P no so bdp Tv m mq m' a a (a + 1)); [ lia | intros; lia | exact A1 | ].
  destruct NR as ((R1 & _ & R2) & (R3 & _ & R4) & (R5 & _ & R6)). unfold near in *.
  assert (NC : ncells (tx1 tr) (tx2 tr) (tx3 tr) (tz1 tr) (tz2 tr) (tz3 tr) <= 4) by (apply ncells_4; unfold min3, max3; lia).
  apply (put_run ge Hcenv P no so LY bnp bna bsa bdp Snp Sna Ssa Sdp Gl lo Hlo (f_node F) (f_cell F) (f_min F) (f_max F) (f_low F) (f_upp F)
    Tv mq t m' vr n a tr HT H2 H1); try assumption; try (unfold OW.SP_CAP, OW.NP_CAP, s16; lia).
  exact (ad_sep _ _ _ _ _ _ _ _ _ _ A1).
Qed.

(* SURFACE_DEFAULT keeps the camera out: the new flags are SURFACE_FLAG_DYNAMIC alone *)
Lemma nocam0 : forall m t m' vr, eval_funcall function_entry2 ge m (Internal SL.f_surf_has_no_cam_collision) [Vint (Int.repr 0)] t m' vr ->
  vr = Vint (Int.repr 0) /\ m' = m.
Proof.
  intros m t m' vr H. fstart SL.f_surf_has_no_cam_collision. stp. stp. stp.
  apply wp_switch; [ exact Hcenv | ]. evs. intros k Ek. injection Ek as <-.
  match goal with |- wp _ _ ?s _ _ _ => let r := eval vm_compute in s in change s with r end. stp. stp. cbn [outcome_switch]. stp. unfold Post; evs. split; reflexivity.
Qed.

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
Local Notation ad_sep := (SurfPut.ad_sep ge P no so bdp).
Local Notation KO := (SurfObj.KO V C).
Variable U : Z -> Z -> Z -> Z -> Prop.
Notation TU c := (TU c U).
Definition KF (nt k : Z) : lenv := (SL._flags, Vint (Int.repr 1)) :: KO nt k.

Theorem surfaces_adds : forall m t m' vr n a d nt nv sh c Ob oo, 0 <= n -> lo <= n -> 0 <= a -> a + nt <= OW.SP_CAP -> n + 4 * nt <= OW.NP_CAP ->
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
      destruct TR as [R1' R2' R3' R4' R5' R6' R7' R8' R9' R10' R11' R12' R13' (l & h & L6 & L8 & Rlh) _ (oof & L40)]. unfold wd in *.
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
          [ | exact EV2 ].
        constructor; unfold wd; unfold fl8; cbv iota; try kk; [ exact R13' | | exists oof; kk ].
        exists l, h. split; [ kk | split; [ kk | exact Rlh ] ]. }
      repeat match goal with K : Mem.load _ _ _ _ = Some ?v |- _ => lazymatch v with context [tr] => clear K | context [l] => clear K | context [h] => clear K | context [oof] => clear K end end.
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
