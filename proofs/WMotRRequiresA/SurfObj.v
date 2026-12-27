(* ===================================================================== *)
(* SurfObj (GOAL 2): load_object_surfaces, from its generated body        *)
(* (2026-12-25).  nt triangles whose vertices are near the object take    *)
(* at most nt surface slots and 4 nodes each; every new slot names the    *)
(* running object; every partition list keeps what it held and stays a    *)
(* list of handed-out nodes and surfaces.                                 *)
(*   lst m n a : the loader's state, n nodes and a surfaces handed out    *)
(*   grew X m m' n n' a a' obj : from (n, a) to (n', a')                  *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require memory.
From SM64.Proofs.WMotRRequiresA Require WMotRLevel WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLists SurfLeaves SurfAdd SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
Import ListNotations.
Local Open Scope Z_scope.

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
Record fns : Prop := {
  f_node : is_fn ge SL._alloc_surface_node SL.f_alloc_surface_node;
  f_cell : is_fn ge SL._add_surface_to_cell SL.f_add_surface_to_cell;
  f_min : is_fn ge SL._min_3 SL.f_min_3; f_max : is_fn ge SL._max_3 SL.f_max_3;
  f_low : is_fn ge SL._lower_cell_index SL.f_lower_cell_index; f_upp : is_fn ge SL._upper_cell_index SL.f_upper_cell_index;
  f_surf : is_fn ge SL._alloc_surface SL.f_alloc_surface; f_add : is_fn ge SL._add_surface SL.f_add_surface;
  f_read : is_fn ge SL._read_surface_data SL.f_read_surface_data;
  f_force : is_fn ge SL._surface_has_force SL.f_surface_has_force;
  f_nocam : is_fn ge SL._surf_has_no_cam_collision SL.f_surf_has_no_cam_collision;
  f_seg : is_fn ge SL._segmented_to_virtual memory.f_segmented_to_virtual }.
Hypothesis F : fns.
Hypothesis Hsq : forall va m v m', calls ge SL._sqrtf va m v m' -> m' = m.
Hypothesis Hsv : forall x m v m', sqrt_in x = true -> calls ge SL._sqrtf [Vsingle x] m v m' -> v = Vsingle (Float32.sqrt x).

Record lst (m : mem) (n a : Z) : Prop := {
  l_np : Mem.load Mint32 m bnp 0 = Some (Vptr P no);
  l_sp : Mem.load Mint32 m bsp 0 = Some (Vptr P so);
  l_na : Mem.load Mint32 m bna 0 = Some (Vint (Int.repr n));
  l_sa : Mem.load Mint32 m bsa 0 = Some (Vint (Int.repr a));
  l_ok : part_ok ge P no so m n a;
  l_lo : dyn_lo P no bdp m lo;
  l_vP : Mem.valid_block m P;
  l_vp : forall id bp, phead ge id bp -> Mem.valid_block m bp }.

(* what loading writes: the counters, the new nodes, the `next` of an old
   dynamic node, the new surfaces, the dynamic partition's cells *)
Definition Fld (n n' a a' : Z) : reg := fun b z =>
  rng bna 0 4 b z \/ rng bsa 0 4 b z \/ rng P (N0 + 8 * n) (8 * (n' - n)) b z
  \/ (exists k, lo <= k < n /\ rng P (N0 + 8 * k) 4 b z) \/ rng P (S0 + 48 * a) (48 * (a' - a)) b z
  (* a head's first word only: never the second (`surface`) *)
  \/ (b = bdp /\ exists j, 0 <= j < 768 /\ 8 * j <= z < 8 * j + 4).
Definition srng (a a' : Z) (s : val) : Prop := exists i, a <= i < a' /\ s = Vptr P (Ptrofs.repr (S0 + 48 * i)).
(* c : the transform's translation, whole units; every new surface's x and z are near it *)
Record grew (X : reg) (m m' : mem) (n n' a a' : Z) (obj : val) (c : Z -> Z) : Prop := {
  g_a : a <= a';
  g_n : n <= n' <= n + 4 * (a' - a);
  g_fr : fr (fun b z => Fld n n' a a' b z \/ X b z) m m';
  g_pg : pgrow ge P no m m' n n' (srng a a');
  g_st : lst m' n' a';
  g_ob : forall i, a <= i < a' -> Mem.load Mint32 m' P (S0 + 48 * i + 44) = Some obj;
  g_sv : forall i, a <= i < a' -> sverts P so m' i c }.
Lemma sv_keep : forall X m m' i c, fr X m m' -> (forall z, S0 + 48 * i <= z < S0 + 48 * i + 48 -> ~ X P z) -> sverts P so m i c -> sverts P so m' i c.
Proof.
  intros X m m' i c H N (x1 & x2 & x3 & z1 & z2 & z3 & X1 & X2 & X3 & Z1 & Z2 & Z3 & R1 & R2 & R3 & R4 & R5 & R6 & ny & Y & Fy). exists x1, x2, x3, z1, z2, z3.
  repeat (split; [ apply (fr_keep _ _ _ _ _ _ _ H); [ assumption | cbn [size_chunk]; intros y Hy; apply N; lia ] | ]).
  repeat (split; [ assumption | ]). exists ny. split; [ | exact Fy ].
  apply (fr_keep _ _ _ _ _ _ _ H); [ assumption | cbn [size_chunk]; intros y Hy; apply N; lia ].
Qed.
(* the extra stores X are not to a global the loader's state reads, nor to
   the pools' block (the object pool is a global, so not "no global") *)
Definition ldr : list ident := [ SL._sSurfaceNodePool; SL._sSurfacePool; SL._gSurfaceNodesAllocated; SL._gSurfacesAllocated ] ++ FloorList.part_ids.
Definition apart (X : reg) : Prop := forall b z, X b z -> b <> P /\ forall g, In g ldr -> Genv.find_symbol ge g <> Some b.
Lemma ldr_part : forall id, In id FloorList.part_ids -> In id ldr.
Proof. intros id I. apply in_or_app. right. exact I. Qed.
Ltac inl := unfold ldr; cbn [app In]; tauto.

Lemma Fld_mono : forall n1 n1' a1 a1' n2 n2' a2 a2' b z, 0 <= n2 <= n1 -> lo <= n2 -> n1 <= n1' <= n2' -> a2 <= a1 -> a1 <= a1' <= a2' ->
  Fld n1 n1' a1 a1' b z -> Fld n2 n2' a2 a2' b z.
Proof.
  intros n1 n1' a1 a1' n2 n2' a2 a2' b z H1 H2 H3 H4 H5 [A | [A | [(-> & A) | [(k & K & (-> & A)) | [(-> & A) | A]]]]].
  - left; exact A.
  - right; left; exact A.
  - right; right; left. split; [ reflexivity | lia ].
  - destruct (Z_lt_dec k n2).
    + do 3 right; left. exists k. split; [ lia | split; [ reflexivity | lia ] ].
    + right; right; left. split; [ reflexivity | lia ].
  - do 4 right; left. split; [ reflexivity | lia ].
  - do 5 right. exact A.
Qed.
Lemma grew_refl : forall X m n a obj c, lst m n a -> grew X m m n n a a obj c.
Proof.
  intros X m n a obj c L. constructor; try lia; [ apply fr_refl | | exact L ].
  apply (pgrow_refl ge P no so m n a). exact (l_ok _ _ _ L).
Qed.
Lemma grew_trans : forall X m1 m2 m3 n1 n2 n3 a1 a2 a3 obj c, apart X -> 0 <= n1 -> lo <= n1 -> 0 <= a1 -> a3 <= 2300 -> n3 <= 7000 ->
  grew X m1 m2 n1 n2 a1 a2 obj c -> grew X m2 m3 n2 n3 a2 a3 obj c -> grew X m1 m3 n1 n3 a1 a3 obj c.
Proof.
  intros X m1 m2 m3 n1 n2 n3 a1 a2 a3 obj c AX H1 H2 H3 H4 H5 A B. pose proof (lay no so LY) as Hl.
  pose proof (g_a _ _ _ _ _ _ _ _ _ A). pose proof (g_a _ _ _ _ _ _ _ _ _ B). pose proof (g_n _ _ _ _ _ _ _ _ _ A). pose proof (g_n _ _ _ _ _ _ _ _ _ B).
  assert (NF : forall i y, a1 <= i < a2 -> S0 + 48 * i <= y < S0 + 48 * i + 48 -> ~ (Fld n2 n3 a2 a3 P y \/ X P y)).
  { intros i y Hi Hy [[(E & _) | [(E & _) | [(_ & Q) | [(k & K & (_ & Q)) | [(_ & Q) | (E & _)]]]]] | I].
    + exact (Gl _ _ Sna (eq_sym E)).
    + exact (Gl _ _ Ssa (eq_sym E)).
    + lia.
    + lia.
    + lia.
    + exact (Gl _ _ Sdp (eq_sym E)).
    + exact (proj1 (AX _ _ I) eq_refl). }
  constructor; try lia.
  - eapply fr_trans; [ eapply fr_impl; [ | exact (g_fr _ _ _ _ _ _ _ _ _ A) ] | eapply fr_impl; [ | exact (g_fr _ _ _ _ _ _ _ _ _ B) ] ];
      intros b z _ [I | I]; try (right; exact I); left; eapply Fld_mono; try exact I; lia.
  - apply (pgrow_trans ge P no m1 m2 m3 n1 n2 n3); [ lia | | ].
    + eapply pgrow_W; [ | exact (g_pg _ _ _ _ _ _ _ _ _ A) ]. intros s (i & Hi & ->). exists i. split; [ lia | reflexivity ].
    + eapply pgrow_W; [ | exact (g_pg _ _ _ _ _ _ _ _ _ B) ]. intros s (i & Hi & ->). exists i. split; [ lia | reflexivity ].
  - exact (g_st _ _ _ _ _ _ _ _ _ B).
  - intros i Hi. destruct (Z_lt_dec i a2) as [L | L]; [ | apply (g_ob _ _ _ _ _ _ _ _ _ B); lia ].
    apply (fr_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ B) (g_ob _ _ _ _ _ _ _ _ _ A i ltac:(lia))).
    cbn [size_chunk]. intros y Hy. apply (NF i y); lia.
  - intros i Hi. destruct (Z_lt_dec i a2) as [L | L]; [ | apply (g_sv _ _ _ _ _ _ _ _ _ B); lia ].
    apply (sv_keep _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ B)); [ | exact (g_sv _ _ _ _ _ _ _ _ _ A i ltac:(lia)) ].
    intros y Hy. apply (NF i y); lia.
Qed.

(* stores that miss the partitions and the node pool keep every list *)
Lemma pgrow_quiet : forall Q m m' n a W, lst m n a -> fr Q m m' -> (forall id bp z, phead ge id bp -> ~ Q bp z) ->
  (forall z, N0 <= z < N0 + 56000 -> ~ Q P z) -> pgrow ge P no m m' n n W.
Proof.
  intros Q m m' n a W L H N1 N2 id bp z hd' Hp L'. pose proof (lay0 no so LY) as Hl0.
  rewrite (fr_load _ _ _ _ _ _ H (l_vp _ _ _ L _ _ Hp) (fun i _ => N1 id bp i Hp)) in L'.
  destruct (l_ok _ _ _ L _ _ _ _ Hp L') as (ns & ss & K & _). exists hd', ns, ss, ns, ss.
  split; [ exact L' | split; [ exact K | split ] ].
  - apply (nl_ext P no m); [ exact K | ]. intros y I.
    destruct (proj1 (in_np_iff no Hl0 _) (nl_np _ _ _ _ _ _ K _ I)) as (k & Kk & ->).
    split; apply (fr_load _ _ _ _ _ _ H (l_vP _ _ _ L)); cbn [size_chunk]; intros i Hi; apply N2; lia.
  - split; [ auto | split; [ auto | split; apply incl_refl ] ].
Qed.

Lemma WL_fld : forall n n' a a' ch b z v i, WL P no so bna bdp lo n n' a a' ch b z v -> z <= i < z + size_chunk ch -> Fld n n' a a' b i.
Proof.
  intros n n' a a' ch b z v i [(-> & -> & -> & _) | [(-> & A1 & A2) | [(-> & -> & (k & K1 & K2 & ->) & _) | [(-> & -> & j & J & ->) | (-> & -> & (j & J & ->) & _)]]]] Hi; cbn [size_chunk] in Hi.
  - left. split; [ reflexivity | lia ].
  - right; right; left. split; [ reflexivity | lia ].
  - do 3 right; left. exists k. split; [ lia | split; [ reflexivity | lia ] ].
  - do 4 right; left. split; [ reflexivity | lia ].
  - do 5 right. split; [ reflexivity | exists j; lia ].
Qed.

(* surface a filled in, then linked *)
Lemma surf_step : forall X m mq m' t vr n a c obj, apart X -> 0 <= n -> lo <= n -> 0 <= a < 2300 -> n + 4 <= 7000 ->
  -20000 <= c 0 <= 20000 -> -20000 <= c 2 <= 20000 -> 1 <= c 3 <= 2 -> lst m n a ->
  fr (fun b z => rng bsa 0 4 b z \/ rng P (S0 + 48 * a) 48 b z \/ X b z) m mq ->
  Mem.load Mint32 mq bsa 0 = Some (Vint (Int.repr (a + 1))) -> sverts P so mq a c -> Mem.load Mint32 mq P (S0 + 48 * a + 44) = Some obj ->
  eval_funcall function_entry2 ge mq (Internal SL.f_add_surface) [Vptr P (Ptrofs.repr (S0 + 48 * a)); Vint (Int.repr 1)] t m' vr ->
  exists n', grew X m m' n n' a (a + 1) obj c.
Proof.
  intros X m mq m' t vr n a c obj AX H1 H2 H3 H4 C0 C2 Hr L H Lsa SV Lob EV. pose proof (lay no so LY) as Hl.
  set (Q := fun b z => rng bsa 0 4 b z \/ rng P (S0 + 48 * a) 48 b z \/ X b z) in *.
  assert (Pne : forall id bp, phead ge id bp -> bp <> P /\ bp <> bna /\ bp <> bsa) by (exact (ph_ne ge P bna bsa Sna Ssa Gl)).
  assert (NQ1 : forall id bp z, phead ge id bp -> ~ Q bp z).
  { intros id bp z Hp [(E & _) | [(E & _) | I]]; [ exact (proj2 (proj2 (Pne _ _ Hp)) E) | exact (proj1 (Pne _ _ Hp) E) | exact (proj2 (AX _ _ I) _ (ldr_part _ (proj1 Hp)) (proj2 Hp)) ]. }
  assert (NQ2 : forall z, N0 <= z < N0 + 56000 -> ~ Q P z).
  { intros z Hz [(E & _) | [(_ & I) | I]]; [ exact (Gl _ _ Ssa (eq_sym E)) | lia | exact (proj1 (AX _ _ I) eq_refl) ]. }
  assert (NQ3 : forall g b z, In g ldr -> Genv.find_symbol ge g = Some b -> b <> bsa -> ~ Q b z).
  { intros g b z Ig E Nb [(E1 & _) | [(E1 & _) | I]]; [ exact (Nb E1) | exact (Gl _ _ E E1) | exact (proj2 (AX _ _ I) _ Ig E) ]. }
  pose proof (ne_sym ge _ _ _ _ Snp Ssa eq_refl) as D1. pose proof (ne_sym ge _ _ _ _ Ssp Ssa eq_refl) as D2. pose proof (ne_sym ge _ _ _ _ Sna Ssa eq_refl) as D3.
  pose proof (ne_sym ge _ _ _ _ Snp Sna eq_refl) as D4. pose proof (ne_sym ge _ _ _ _ Ssp Sna eq_refl) as D5. pose proof (ne_sym ge _ _ _ _ Snp Sdp eq_refl) as D6.
  pose proof (ne_sym ge _ _ _ _ Ssp Sdp eq_refl) as D7. pose proof (ne_sym ge _ _ _ _ Ssa Sdp eq_refl) as D8.
  set (sf := Vptr P (Ptrofs.repr (S0 + 48 * a))) in *.
  assert (Wsf : forall s, sf = s -> srf P so (a + 1) s) by (intros s <-; exists a; split; [ lia | reflexivity ]).
  pose proof (pgrow_quiet Q m mq n a (eq sf) L H NQ1 NQ2) as Pg0.
  assert (Ok : part_ok ge P no so mq n 2300).
  { apply (pgrow_ok ge P no so m mq n n a 2300 (eq sf)); [ lia | lia | | exact (l_ok _ _ _ L) | exact Pg0 ].
    intros s E. destruct (Wsf s E) as (i & Hi & ->). exists i. split; [ lia | reflexivity ]. }
  pose proof (pgrow_lo ge P no bdp Sdp m mq n n (eq sf) lo H2 (l_lo _ _ _ L) Pg0) as Lo2.
  pose proof (fr_keep _ _ _ _ _ _ _ H (l_np _ _ _ L) (fun i _ => NQ3 SL._sSurfaceNodePool _ i ltac:(inl) Snp D1)) as Lnp.
  pose proof (fr_keep _ _ _ _ _ _ _ H (l_sp _ _ _ L) (fun i _ => NQ3 SL._sSurfacePool _ i ltac:(inl) Ssp D2)) as Lsp.
  pose proof (fr_keep _ _ _ _ _ _ _ H (l_na _ _ _ L) (fun i _ => NQ3 SL._gSurfaceNodesAllocated _ i ltac:(inl) Sna D3)) as Lna.
  destruct SV as (x1 & x2 & x3 & z1 & z2 & z3 & X1 & X2 & X3 & Z1 & Z2 & Z3 & Rx1 & Rx2 & Rx3 & Rz1 & Rz2 & Rz3 & ny & Ly & Fy). unfold near in *.
  assert (NC : ncells x1 x2 x3 z1 z2 z3 <= 4) by (apply ncells_4; unfold min3, max3; lia).
  pose proof (ncells_256 x1 x2 x3 z1 z2 z3) as NC0.
  unshelve epose proof (add_surface_run ge Hcenv P no so LY bnp bna bsa bdp Snp Sna Ssa Sdp Gl lo Hlo (f_node F) (f_cell F) (f_min F) (f_max F) (f_low F) (f_upp F)
    mq mq t m' vr n n a a (a + 1) (eq sf) x1 x2 x3 z1 z2 z3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EV) as EV2.
  all: try assumption; try reflexivity; try (unfold OW.SP_CAP, OW.NP_CAP, s16; lia).
  { intros s E; destruct (Wsf s E) as (i & Hi & ->); exists i; split; [ unfold OW.SP_CAP; lia | reflexivity ]. }
  { constructor; [ lia | exact Lnp | exact Lna | exact Ok | exact Lo2 | apply ch_nil | exact (pgrow_refl ge P no so mq n _ _ Ok) ]. }
  clear EV. rename EV2 into EV.
  set (n' := n + ncells x1 x2 x3 z1 z2 z3) in *. assert (Hn' : n <= n' <= n + 4) by (unfold n'; lia). clearbody n'.
  destruct EV as [_ Np2 Na2 _ Lo3 Ch Pg]. 
  assert (F2 : fr (Fld n n' a (a + 1)) mq m') by (eapply fr_chain; [ exact Ch | intros ch b z v i W Hi; exact (WL_fld _ _ _ _ _ _ _ _ _ W Hi) ]).
  assert (WK : forall D, D <> bna -> D <> P -> D <> bdp -> Mem.load Mint32 m' D 0 = Mem.load Mint32 mq D 0).
  { intros D A1 A2 A3. apply (chain_load _ Mint32 D 0 _ _) with (2 := Ch). intros ch b z v w. left.
    destruct w as [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | (-> & _)]]]]; congruence. }
  exists n'. constructor; try lia.
  - eapply fr_trans; [ eapply fr_impl; [ | exact H ] | eapply fr_impl; [ | exact F2 ]; intros b z _ I; left; exact I ].
    intros b z _ [I | [I | I]]; [ left; right; left; exact I | left; do 4 right; left | right; exact I ].
    replace (48 * (a + 1 - a)) with 48 by lia. exact I.
  - eapply pgrow_W; [ | eapply (pgrow_trans ge P no m mq m' n n n'); [ lia | exact Pg0 | exact Pg ] ]. intros s <-. exists a. split; [ lia | reflexivity ].
  - constructor.
    + exact Np2.
    + rewrite (WK bsp D5 (Gl _ _ Ssp) D7). exact Lsp.
    + exact Na2.
    + rewrite (WK bsa (not_eq_sym D3) (Gl _ _ Ssa) D8). exact Lsa.
    + apply (pgrow_ok ge P no so m m' n n' a (a + 1) (eq sf)); [ lia | lia | exact Wsf | exact (l_ok _ _ _ L) | eapply pgrow_trans; [ | exact Pg0 | exact Pg ]; lia ].
    + exact Lo3.
    + exact (fr_valid _ _ _ _ F2 (fr_valid _ _ _ _ H (l_vP _ _ _ L))).
    + intros id bp Hp. exact (fr_valid _ _ _ _ F2 (fr_valid _ _ _ _ H (l_vp _ _ _ L _ _ Hp))).
  - intros i Hi. replace i with a by lia. rewrite <- Lob.
    apply (chain_load _ Mint32 P (S0 + 48 * a + 44) _ _) with (2 := Ch).
    intros ch b z v [(-> & _) | [(_ & A1 & A2) | [(_ & -> & (k & K1 & K2 & ->) & _) | [(_ & -> & j & J & ->) | (-> & _)]]]]; cbn [size_chunk].
    + left. exact (Gl _ _ Sna).
    + right. lia.
    + right. lia.
    + right. lia.
    + left. exact (Gl _ _ Sdp).
  - assert (KL : forall ch0 d0, 10 <= d0 -> d0 + size_chunk ch0 <= 40 -> Mem.load ch0 m' P (S0 + 48 * a + d0) = Mem.load ch0 mq P (S0 + 48 * a + d0)).
    { intros ch0 d0 Hd0 Hd1. pose proof (size_chunk_pos ch0). apply (chain_load _ ch0 P (S0 + 48 * a + d0) _ _) with (2 := Ch).
      intros ch b z v [(-> & _) | [(_ & A1 & A2) | [(_ & -> & (k & K1 & K2 & ->) & _) | [(_ & -> & j & J & ->) | (-> & _)]]]]; cbn [size_chunk].
      + left. exact (Gl _ _ Sna).
      + right. lia.
      + right. lia.
      + right. lia.
      + left. exact (Gl _ _ Sdp). }
    intros i Hi. replace i with a by lia. exists x1, x2, x3, z1, z2, z3.
    repeat (split; [ rewrite KL by (cbn [size_chunk]; lia); assumption | ]). unfold near.
    repeat (split; [ lia | ]). exists ny. split; [ rewrite KL by (cbn [size_chunk]; lia); exact Ly | exact Fy ].
Qed.

Lemma grew_X : forall (X X' : reg) m m' n n' a a' obj c, (forall b z, X b z -> X' b z) -> grew X m m' n n' a a' obj c -> grew X' m m' n n' a a' obj c.
Proof.
  intros X X' m m' n n' a a' obj c I [A N Fr Pg St Ob Sv]. constructor; try assumption.
  eapply fr_impl; [ | exact Fr ]. intros b z _ [K | K]; [ left; exact K | right; exact (I _ _ K) ].
Qed.
(* stores elsewhere: no growth *)
Lemma grew_quiet : forall X m m' n a obj c, lo <= n -> apart X -> lst m n a -> fr X m m' -> grew X m m' n n a a obj c.
Proof.
  intros X m m' n a obj c Hn AX L H.
  assert (NG : forall g b z, In g ldr -> Genv.find_symbol ge g = Some b -> ~ X b z) by (intros g b z Ig E I; exact (proj2 (AX _ _ I) _ Ig E)).
  assert (Pg : pgrow ge P no m m' n n (srng a a)).
  { apply (pgrow_quiet X m m' n a _ L H); [ intros id bp z (Ii & E); exact (NG _ _ z (ldr_part _ Ii) E) | intros z _ I; exact (proj1 (AX _ _ I) eq_refl) ]. }
  constructor; [ lia | lia | eapply fr_impl; [ | exact H ]; intros b z _ I; right; exact I | exact Pg | | intros i Hi; lia | intros i Hi; lia ].
  constructor.
  - exact (fr_keep _ _ _ _ _ _ _ H (l_np _ _ _ L) (fun i _ => NG SL._sSurfaceNodePool _ i ltac:(inl) Snp)).
  - exact (fr_keep _ _ _ _ _ _ _ H (l_sp _ _ _ L) (fun i _ => NG SL._sSurfacePool _ i ltac:(inl) Ssp)).
  - exact (fr_keep _ _ _ _ _ _ _ H (l_na _ _ _ L) (fun i _ => NG SL._gSurfaceNodesAllocated _ i ltac:(inl) Sna)).
  - exact (fr_keep _ _ _ _ _ _ _ H (l_sa _ _ _ L) (fun i _ => NG SL._gSurfacesAllocated _ i ltac:(inl) Ssa)).
  - apply (pgrow_ok ge P no so m m' n n a a (srng a a)); [ lia | lia | intros s (i & Hi & _); lia | exact (l_ok _ _ _ L) | exact Pg ].
  - exact (pgrow_lo ge P no bdp Sdp m m' n n _ lo Hn (l_lo _ _ _ L) Pg).
  - exact (fr_valid _ _ _ _ H (l_vP _ _ _ L)).
  - intros id bp Hp. exact (fr_valid _ _ _ _ H (l_vp _ _ _ L _ _ Hp)).
Qed.

(* the two type tests and segmented_to_virtual: no store; SURFACE_DEFAULT has no force *)
Lemma force_run : forall m t m' vr, eval_funcall function_entry2 ge m (Internal SL.f_surface_has_force) [Vint (Int.repr 0)] t m' vr ->
  vr = Vint (Int.repr 0) /\ m' = m.
Proof.
  intros m t m' vr H. fstart SL.f_surface_has_force. stp. stp. stp.
  apply wp_switch; [ exact Hcenv | ]. evs. intros k Ek. injection Ek as <-.
  match goal with |- wp _ _ ?s _ _ _ => let r := eval vm_compute in s in change s with r end. stp. stp. cbn [outcome_switch]. stp. unfold Post; evs. split; reflexivity.
Qed.
Lemma nocam_run : forall m t m' vr, eval_funcall function_entry2 ge m (Internal SL.f_surf_has_no_cam_collision) [Vint (Int.repr 0)] t m' vr -> m' = m.
Proof.
  intros m t m' vr H. fstart SL.f_surf_has_no_cam_collision. stp. stp. stp.
  apply wp_switch; [ exact Hcenv | ]. evs. intros k Ek. injection Ek as <-.
  match goal with |- wp _ _ ?s _ _ _ => let r := eval vm_compute in s in change s with r end. stp. stp. cbn [outcome_switch]. stp. unfold Post; evs. reflexivity.
Qed.
Lemma seg_run : forall m t m' vr va, eval_funcall function_entry2 ge m (Internal memory.f_segmented_to_virtual) va t m' vr -> m' = m.
Proof.
  intros m t m' vr va H. fstart memory.f_segmented_to_virtual.
  apply wp_ret; [ exact Hcenv | ]. unfold Post. evs.
  destruct va as [| v va]; evs; [ intros v; apply cst_any; intro; apply cst_any; intro; reflexivity | ].
  apply cst_any; intro; apply cst_any; intro; reflexivity.
Qed.

Variables (V C B : block).
Hypothesis NCP : C <> P /\ forall g, Genv.find_symbol ge g <> Some C.
Hypothesis NVP : V <> P /\ V <> C /\ forall g, Genv.find_symbol ge g <> Some V.
(* the mesh is in none of the blocks written *)
Hypothesis NBP : B <> P /\ B <> C /\ B <> bna /\ B <> bsa /\ B <> bdp.
Definition Xc : reg := rng C 0 4.
Lemma Xc_apart : apart Xc.
Proof. intros b z (-> & _). split; [ exact (proj1 NCP) | intros g _; exact (proj2 NCP g) ]. Qed.
Definition none : reg := fun _ _ => False.
Lemma none_apart : apart none.
Proof. intros b z []. Qed.
(* a block no loader store reaches *)
Definition far (D : block) : Prop := D <> P /\ D <> bna /\ D <> bsa /\ D <> bdp.
Lemma far_Fld : forall D n n' a a' z, far D -> ~ Fld n n' a a' D z.
Proof. intros D n n' a a' z (A1 & A2 & A3 & A4) [(E & _) | [(E & _) | [(E & _) | [(k & _ & (E & _)) | [(E & _) | (E & _)]]]]]; congruence. Qed.
Lemma far_V : far V.
Proof. destruct NVP as (A & _ & G). split; [ exact A | split; [ | split ] ]; intros ->; [ exact (G _ Sna) | exact (G _ Ssa) | exact (G _ Sdp) ]. Qed.
Lemma far_C : far C.
Proof. destruct NCP as (A & G). split; [ exact A | split; [ | split ] ]; intros E; rewrite E in G; [ exact (G _ Sna) | exact (G _ Ssa) | exact (G _ Sdp) ]. Qed.
Lemma far_B : far B.
Proof. destruct NBP as (A1 & _ & A2 & A3 & A4). exact (conj A1 (conj A2 (conj A3 A4))). Qed.
Lemma far_co : far bco.
Proof. split; [ exact (Gl _ _ Sco) | split; [ exact (ne_sym ge _ _ _ _ Sco Sna eq_refl) | split; [ exact (ne_sym ge _ _ _ _ Sco Ssa eq_refl) | exact (ne_sym ge _ _ _ _ Sco Sdp eq_refl) ] ] ]. Qed.

(* one round of the loop: what is known of the temps, k triangles read *)
Definition KO (nt k : Z) : lenv :=
  [ (SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertexData, Vptr V (Ptrofs.repr 0)); (SL._surfaceType, Vint (Int.repr 0));
    (SL._numSurfaces, Vint (Int.repr nt)); (SL._hasForce, Vint (Int.repr 0)); (SL._i, Vint (Int.repr k)) ].

Theorem surfaces_run : forall m t m' vr n a d nt nv sh c Ob oo, 0 <= n -> lo <= n -> 0 <= a -> a + nt <= OW.SP_CAP -> n + 4 * nt <= OW.NP_CAP ->
  0 <= nt -> 0 <= nv <= 200 -> (forall j, 0 <= j < 3 -> -20000 <= c j <= 20000) -> 1 <= c 3 <= 2 -> 0 <= d -> d + 2 * (2 + 3 * nt) <= 4294967295 ->
  sh 0 = 0 -> sh 1 = nt -> (forall q, 0 <= q < 3 * nt -> 0 <= sh (2 + q) < nv) ->
  lst m n a -> dat m B d (2 + 3 * nt) sh -> verts m V nv c (224 * c 3) -> Mem.load Mint32 m C 0 = Some (Vptr B (Ptrofs.repr d)) ->
  Mem.load Mint32 m bco 0 = Some (Vptr Ob oo) ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_surfaces) [Vptr C (Ptrofs.repr 0); Vptr V (Ptrofs.repr 0)] t m' vr ->
  exists n' a', a' <= a + nt /\ grew Xc m m' n n' a a' (Vptr Ob oo) c /\ Mem.load Mint32 m' C 0 = Some (Vptr B (Ptrofs.repr (d + 4 + 6 * nt))).
Proof.
  intros m t m' vr n a d nt nv sh c Ob oo H1 H2 H3 H4 H5 H6 Hnv Hc Hr Hd1 Hd2 Sh0 Sh1 Shi L DT VT LC LO H. unfold OW.SP_CAP, OW.NP_CAP in *.
  destruct (DT 0 ltac:(lia)) as (L0 & _). destruct (DT 1 ltac:(lia)) as (L1 & _). rewrite Sh0 in L0. rewrite Sh1 in L1.
  replace (d + 2 * 0) with d in L0 by lia. replace (d + 2 * 1) with (d + 2) in L1 by lia.
  assert (NCB : B <> C) by exact (proj1 (proj2 NBP)). assert (NcoC : bco <> C) by (intros ->; exact (proj2 NCP _ Sco)).
  pose proof L as L'. pose proof DT as DT'. pose proof VT as VT'. assert (LO0 : forall _ : unit, Mem.load Mint32 m bco 0 = Some (Vptr Ob oo)) by (intros _; exact LO). clear L DT VT.
  fstart SL.f_load_object_surfaces.
  stp. stp. stp. lds. stp. lds. stp. stp. stp. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov. rename S into S1.
  stp. stp. stp. lds. stp. lds. stp. stp. stp. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov. rename S into S2.
  stp. stp. stp. sx. callee (f_force F) ma EV. apply force_run in EV as (-> & ->). stp. sx.
  stp. stp. stp. sx. callee (f_nocam F) ma EV. apply nocam_run in EV as ->. stp. anyv. stp. sany.
  match goal with S2 : Mem.store _ _ _ _ _ = Some ?x |- wp _ _ _ _ _ ?x => rename x into m0 end.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m0 /\
     lsub [ (SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertexData, Vptr V (Ptrofs.repr 0)); (SL._surfaceType, Vint (Int.repr 0));
            (SL._numSurfaces, Vint (Int.repr nt)); (SL._hasForce, Vint (Int.repr 0)) ] L).
  { stp. stp. intros bw _. evs. anyv. callee (f_seg F) ma EV. apply seg_run in EV as ->.
    stp. stp. gl. evs. lds. stp. stp. intros ? _. stp. anyv. apply cond_any; stp; sx; (split; [ reflexivity | split; [ reflexivity | known ] ]). }
  intros o Lx mz (-> & -> & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb Lx.
  set (obj := Vptr Ob oo) in *.
  assert (LC0 : Mem.load Mint32 m0 C 0 = Some (Vptr B (Ptrofs.repr (d + 4)))).
  { match goal with K : Mem.load Mint32 m0 C 0 = Some (Vptr B (Ptrofs.repr ?x)) |- _ => replace (d + 4) with x by lia; exact K end. }
  assert (G0 : grew Xc m m0 n n a a obj c).
  { apply (grew_quiet Xc m m0 n a obj c H2 Xc_apart L'). eapply fr_trans; eapply fr_store; try eassumption;
      intros i Hi; (split; [ reflexivity | cbn [size_chunk] in Hi; lia ]). }
  assert (Far : forall D mk n1 a1, far D -> D <> C -> grew Xc m mk n n1 a a1 obj c -> forall z, ~ (Fld n n1 a a1 D z \/ Xc D z)).
  { intros D mk n1 a1 FD NC _ z [I | (E & _)]; [ exact (far_Fld _ _ _ _ _ _ FD I) | exact (NC E) ]. }
  assert (LOm : Mem.load Mint32 m bco 0 = Some obj) by exact (LO0 tt).
  repeat match goal with K : Mem.load _ m0 bco _ = _ |- _ => clear K | K : Mem.load _ m0 B _ = _ |- _ => clear K | S : Mem.store _ _ _ _ _ = Some _ |- _ => clear S end.
  stp. stp.
  apply wp_loop with (I := fun L mk => exists k n1 a1, 0 <= k <= nt /\ a1 <= a + k /\ grew Xc m mk n n1 a a1 obj c
     /\ Mem.load Mint32 mk C 0 = Some (Vptr B (Ptrofs.repr (d + 4 + 6 * k))) /\ lsub (KO nt k) L).
  { exists 0, n, a. split; [ lia | split; [ lia | split; [ exact G0 | split; [ replace (d + 4 + 6 * 0) with (d + 4) by lia; exact LC0 | unfold KO; known ] ] ] ]. }
  clear LC0 G0. intros Lx mk (k & n1 & a1 & Hk & Ha1 & G & LCk & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb Lx. unfold KO.
  stp. stp. rewrite lt_repr by lia. destruct (Z.ltb_spec k nt) as [Ek | Ek]; cbn [negb]; stp.
  2: { unfold Post; evs. exists n1, a1. replace k with nt in * by lia. exact (conj Ha1 (conj G LCk)). }
  pose proof (g_a _ _ _ _ _ _ _ _ _ G) as Ga. pose proof (g_n _ _ _ _ _ _ _ _ _ G) as Gn. pose proof (g_st _ _ _ _ _ _ _ _ _ G) as Ls.
  pose proof (dat_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ G) (fun z _ => Far B mk n1 a1 far_B NCB G z) DT') as DTk.
  pose proof (verts_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ G) (fun z _ => Far V mk n1 a1 far_V (proj1 (proj2 NVP)) G z) VT') as VTk.
  pose proof (fr_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ G) LOm (fun z _ => Far bco mk n1 a1 far_co NcoC G z)) as LOk.
  stp. stp. stp. callee (f_read F) m2 EV.
  assert (T1 : exists k1 k2 k3, 0 <= k1 < nv /\ 0 <= k2 < nv /\ 0 <= k3 < nv /\ Mem.load Mint16signed mk B (d + 4 + 6 * k) = Some (Vint (Int.repr k1))
     /\ Mem.load Mint16signed mk B (d + 4 + 6 * k + 2) = Some (Vint (Int.repr k2)) /\ Mem.load Mint16signed mk B (d + 4 + 6 * k + 4) = Some (Vint (Int.repr k3))).
  { exists (sh (2 + 3 * k)), (sh (2 + (3 * k + 1))), (sh (2 + (3 * k + 2))).
    split; [ apply Shi; lia | split; [ apply Shi; lia | split; [ apply Shi; lia | ] ] ].
    replace (d + 4 + 6 * k + 2) with (d + 2 * (2 + (3 * k + 1))) by lia. replace (d + 4 + 6 * k + 4) with (d + 2 * (2 + (3 * k + 2))) by lia.
    replace (d + 4 + 6 * k) with (d + 2 * (2 + 3 * k)) by lia.
    split; [ | split ]; apply DTk; lia. }
  destruct T1 as (k1 & k2 & k3 & K1 & K2 & K3 & T1 & T2 & T3).
  apply (read_run ge Hcenv P no so LY bsp bsa Ssp Ssa Gl (f_surf F) Hsq Hsv mk _ m2 _ V C B (d + 4 + 6 * k) k1 k2 k3 nv c a1) in EV;
    [ | unfold OW.SP_CAP; lia | exact Hnv | exact Hc | exact Hr | lia | lia | exact K1 | exact K2 | exact K3 | exact LCk | exact T1 | exact T2 | exact T3 | exact VTk
      | exact (l_sp _ _ _ Ls) | exact (l_sa _ _ _ Ls) ].
  stp.
  apply wp_mid with (R := fun o L mq => o = Out_normal /\ (exists n2 a2, a2 <= a1 + 1 /\ grew none mk mq n1 n2 a1 a2 obj c) /\ lsub (KO nt k) L).
  { destruct EV as [(-> & ->) | (-> & Lsa2 & Ch & SV)].
    - stp. change (negb (Int.eq (Int.repr 0) (Int.repr 0))) with false. cbn [negb]. stp.
      split; [ reflexivity | split; [ exists n1, a1; split; [ lia | exact (grew_refl _ _ _ _ _ _ Ls) ] | unfold KO; known ] ].
    - pose proof (lay no so LY) as Hl. unfold obj in *. assert (F5 : fr (fun b z => rng bsa 0 4 b z \/ rng P (S0 + 48 * a1) 48 b z \/ none b z) mk m2).
      { eapply fr_chain; [ exact Ch | ]. intros ? ? ? ? i [(-> & -> & -> & _) | (-> & I1 & I2)] Hi; [ left | right; left ]; (split; [ reflexivity | cbn [size_chunk] in Hi; lia ]). }
      assert (LO2 : Mem.load Mint32 m2 bco 0 = Some (Vptr Ob oo)).
      { apply (fr_keep _ _ _ _ _ _ _ F5 LOk). destruct far_co as (Q1 & _ & Q2 & _). intros z _ [(E & _) | [(E & _) | []]]; congruence. }
      clear LOk T1 T2 T3 Ch LCk. destruct SV as (x1 & x2 & x3 & z1 & z2 & z3 & X1 & X2 & X3 & Z1 & Z2 & Z3 & R1 & R2 & R3 & R4 & R5 & R6 & ny & Ly & Fy).
      assert (Nab : bsa <> P) by exact (Gl _ _ Ssa).
      stp. stp. stp. stp. gl. evs. lds. stp. split; [ reflexivity | ]. evs. stov.
      stp. stp. split; [ reflexivity | ]. evs. stoh. stp. stp. stp. split; [ reflexivity | ]. evs. stoh.
      stp. stp. stp. intros ? _. stp. split; [ reflexivity | ]. evs. anyv. stou. stp. stp. split; [ reflexivity | ]. evs. anyv. stou. stp. callee (f_add F) m3 EV2.
      match type of EV2 with eval_funcall _ _ ?x _ _ _ _ _ => rename x into mq end.
      assert (F6 : fr (fun b z => rng bsa 0 4 b z \/ rng P (Ptrofs.unsigned so + 48 * a1) 48 b z \/ none b z) mk mq).
      { eapply fr_trans; [ exact F5 | ]. repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end.
        frs; right; left; (split; [ reflexivity | lia ]). }
      assert (G2 : exists n2, grew none mk m3 n1 n2 a1 (a1 + 1) (Vptr Ob oo) c).
      { eapply (surf_step none mk mq m3 _ _ n1 a1 c (Vptr Ob oo) none_apart ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Hc 0 ltac:(lia)) (Hc 2 ltac:(lia)) Hr Ls F6);
          [ kept | exists x1, x2, x3, z1, z2, z3; repeat (split; [ first [ kept | assumption ] | ]); exists ny; (split; [ kept | exact Fy ]) | kept | exact EV2 ]. }
      destruct G2 as (n2 & G2).
      split; [ reflexivity | split; [ exists n2, (a1 + 1); split; [ lia | exact G2 ] | unfold KO; known ] ]. }
  clear EV m2 T1 T2 T3 K1 K2 K3 k1 k2 k3 DTk VTk LOk.
  intros o Lx mq (-> & (n2 & a2 & Ha2 & G2) & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb Lx. unfold KO.
  pose proof (g_a _ _ _ _ _ _ _ _ _ G2) as Ga2. pose proof (g_n _ _ _ _ _ _ _ _ _ G2) as Gn2.
  assert (LCq : Mem.load Mint32 mq C 0 = Some (Vptr B (Ptrofs.repr (d + 4 + 6 * k)))).
  { apply (fr_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ G2) LCk). intros z _ [I | []]. exact (far_Fld _ _ _ _ _ _ far_C I). }
  (* the data pointer moves three halfwords on *)
  stp. stp. stp. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov. stp. rewrite add_repr.
  match goal with S : Mem.store _ mq C _ _ = Some ?x |- _ => rename x into me;
    assert (F7 : fr Xc mq me) by (eapply fr_store; [ exact S | intros i Hi; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]) end.
  exists (k + 1), n2, a2. split; [ lia | split; [ lia | split; [ | split ] ] ].
  - apply (grew_trans Xc m mk me n n1 n2 a a1 a2 obj c Xc_apart); try lia; [ exact G | ].
    apply (grew_trans Xc mk mq me n1 n2 n2 a1 a2 a2 obj c Xc_apart); try lia.
    + eapply grew_X; [ | exact G2 ]. intros b z [].
    + apply (grew_quiet Xc mq me n2 a2 obj c); [ lia | exact Xc_apart | exact (g_st _ _ _ _ _ _ _ _ _ G2) | exact F7 ].
  - replace (d + 4 + 6 * (k + 1)) with (d + 4 + 6 * k + 2 * 3) by lia. assumption.
  - unfold KO; known.
Qed.
End O.

(* The two real meshes meet the hypotheses: header, nv vertices, one group of
   nt triangles of type 0 with indices below nv, then the end marker 65; the
   box is loaded at scale 2 (bhv_exclamation_box_loop), the lid at scale 1. *)
Definition shf (l : list Z) (i : Z) : Z := nth (Z.to_nat i) l 0.
Definition upto (n : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat n)).
Definition mesh_b (l : list Z) (nv nt s : Z) : bool :=
  let sh := shf l in (sh 1 =? nv) && (sh (2 + 3 * nv) =? 0) && (sh (3 + 3 * nv) =? nt) && (sh (4 + 3 * nv + 3 * nt) =? 65)
  && forallb (fun i => 2 * s * (Z.abs (sh (2 + 3 * i)) + Z.abs (sh (3 + 3 * i)) + Z.abs (sh (4 + 3 * i))) <=? 448) (upto nv)
  && forallb (fun q => (0 <=? sh (4 + 3 * nv + q)) && (sh (4 + 3 * nv + q) <? nv)) (upto (3 * nt)).
Lemma meshes_ok : mesh_b (WMotRLevel.shorts WMotRLevel.box_init) 8 12 2 && mesh_b (WMotRLevel.shorts WMotRLevel.lid_init) 4 2 1 = true.
Proof. vm_compute. reflexivity. Qed.
