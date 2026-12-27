(* ======================================================================= *)
(* LoadSm.v -- a run of the loader at a box or a lid, for SurfMore.grew_sm:  *)
(* sep1 goes on, and every new surface lies near the object (SurfRel.WR).    *)
(*   box_wr, lid_wr   from LoadAdds.load_adds, beside SurfLocm.box_run/lid_run *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers object_list_processor.
From SM64.Proofs.WMotRRequiresA Require WMotRLevel ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLists SurfLeaves SurfAdd SurfFloat SurfXf SurfVerts SurfTov SurfRead SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
From SM64.Proofs.WMotRRequiresA Require Import SurfLocm.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SurfWhich SurfFull SurfPut SurfAdds.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LoadAdds SurfRel.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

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
Theorem load_wr : forall m t m' vr n n' a a' obj c, (forall Y t0, TU c (YU (shf l) nv (c 3 * s) Y) nt (fun i => shf l (2 + 3 * nv + i)) t0 -> GEO t0) -> a + nt <= 2300 -> n' <= 7000 -> a' <= 2300 ->
  ent ge P no so bnp bsp bna bsa bdp bco lo Ob oo B l nt s m n a c -> lst ge P no so bnp bsp bna bsa bdp lo m n a ->
  grew ge P no so bnp bsp bna bsa bdp lo (Sl Ob oo) m m' n n' a a' obj c ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr -> SEP ge m -> SEP ge m' /\ WR ge m m'.
Proof.
  intros m t m' vr n n' a a' obj c HG Ra Rn Ra' EN Ls G H S.
  pose proof (S bnp bdp P no Snp Sdp (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ Ls)) as Sp. pose proof (e_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EN) as (A0 & _). pose proof (e_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EN) as (N0' & N1'). unfold OW.NP_CAP in N1'.
  assert (AO : forall b, Ob = b -> b <> P /\ (forall g, In g ldr -> Genv.find_symbol ge g <> Some b)).
  { intros b <-. split; [ exact (Gl _ _ Sob) | ]. intros g Ig Sg.
    assert (N : forallb (fun g => negb (Pos.eqb object_list_processor._gObjectPool g)) ldr = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in N. pose proof (N g Ig) as Q. cbv beta in Q. rewrite <- (Genv.genv_vars_inj ge _ _ Sg Sob), Pos.eqb_refl in Q. discriminate Q. }
  assert (AQ : apart ge P (Sq Ob oo)) by (intros b z [(E & _) | (E & _)]; exact (AO b (eq_sym E))).
  assert (AL : apart ge P (Sl Ob oo)) by (intros b z [[(E & _) | (E & _)] | [(E & _) | (E & _)]]; exact (AO b (eq_sym E))).
  destruct (load_adds ge Hcenv Hsq Hsv P no so LY bnp bsp bna bsa bdp bco Snp Ssp Sna Ssa Sdp Sco Gl lo Hlo F F2 Ob oo Sob Hoo B gB l nv nt s SB GB Hmb Hln Hsz
      m t m' vr n a c EN (fun _ => Sp) H) as [Q | (_ & n1 & a1 & Y & Ha1 & G1 & _ & Ad)].
  - pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as Ga.
    apply (wr_adds ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp Gl lo (Sl Ob oo) m m' n n' a a' a obj c AL (conj (conj Hlo N0') Rn) ltac:(lia) Ls G (fun _ => False)); [ | intros t0 [] | intros; lia ].
    exact (quiet_adds ge P no so LY bnp bsp bna bsa bdp lo (fun _ => False) (Sq Ob oo) m m' n a AQ Ls Q Sp).
  - pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1) as Gn.
    apply (wr_adds ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp Gl lo (Sl Ob oo) m m' n n1 a a1 a1 (Vptr Ob (Ptrofs.repr oo)) c AL ltac:(lia) ltac:(lia) Ls G1 _ Ad).
    + intros t0 Nr. exact (HG Y t0 Nr).
    + intros i Hi. exists Ob, (Ptrofs.repr oo). exact (g_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1 i Hi).
Qed.
End MESH.

Theorem box_wr : forall B, Genv.find_symbol ge OW.BOXM = Some B -> forall x y z, In (x, y, z) OW.box_xyz ->
  forall m t m' vr n n' a a' obj c, c 0 = x -> y - 64 <= c 1 <= y + 240 -> c 2 = z -> c 3 = 1 -> a + 12 <= 2300 -> n' <= 7000 -> a' <= 2300 ->
  ent ge P no so bnp bsp bna bsa bdp bco lo Ob oo B (WMotRLevel.shorts WMotRLevel.box_init) OW.D_BOX 2 m n a c -> lst ge P no so bnp bsp bna bsa bdp lo m n a ->
  grew ge P no so bnp bsp bna bsa bdp lo (Sl Ob oo) m m' n n' a a' obj c ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr -> SEP ge m -> SEP ge m' /\ WR ge m m'.
Proof.
  intros B SB x y z I9 m t m' vr n n' a a' obj c C0 C1 C2 C3 Ra. destruct meshes_side as (G1 & _ & M1 & _ & Z1 & _).
  apply (load_wr B OW.BOXM _ 8 12 2 SB G1 M1 ltac:(rewrite Z1; lia) ltac:(lia)); [ | exact Ra ].
  intros Y t0 (N & _). exists x, y, z, c. split; [ exact N | split; [ exact C3 | split; [ exact C2 | left; exact (conj I9 (conj C0 C1)) ] ] ].
Qed.
Theorem lid_wr : forall B, Genv.find_symbol ge OW.LIDM = Some B -> forall x y z, In (x, y, z) OW.cannon_lid_xyz ->
  forall m t m' vr n n' a a' obj c, x <= c 0 <= x + 200 -> -20000 <= c 1 <= 20000 -> c 2 = z -> c 3 = 1 -> a + 2 <= 2300 -> n' <= 7000 -> a' <= 2300 ->
  ent ge P no so bnp bsp bna bsa bdp bco lo Ob oo B (WMotRLevel.shorts WMotRLevel.lid_init) OW.D_LID 1 m n a c -> lst ge P no so bnp bsp bna bsa bdp lo m n a ->
  grew ge P no so bnp bsp bna bsa bdp lo (Sl Ob oo) m m' n n' a a' obj c ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr -> SEP ge m -> SEP ge m' /\ WR ge m m'.
Proof.
  intros B SB x y z I9 m t m' vr n n' a a' obj c C0 C1 C2 C3 Ra. destruct meshes_side as (_ & G1 & _ & M1 & _ & Z1).
  apply (load_wr B OW.LIDM _ 4 2 1 SB G1 M1 ltac:(rewrite Z1; lia) ltac:(lia)); [ | exact Ra ].
  intros Y t0 (N & k & _ & U1 & U2 & U3). unfold YU in U1, U2, U3. rewrite C3 in U1, U2, U3.
  assert (FL : flat (shf (WMotRLevel.shorts WMotRLevel.lid_init)) 4).
  { intros i Hi. assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia. destruct E as [-> | [-> | [-> | ->]]]; vm_compute; reflexivity. }
  specialize (U1 ltac:(lia) FL). specialize (U2 ltac:(lia) FL). specialize (U3 ltac:(lia) FL).
  exists x, y, z, c. split; [ exact N | split; [ exact C3 | split; [ exact C2 | right; split; [ exact I9 | split; [ exact C0 | split; [ exact C1 | split; congruence ] ] ] ] ] ].
Qed.
End L.
