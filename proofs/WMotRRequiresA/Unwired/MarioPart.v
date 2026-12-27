(* ======================================================================= *)
(* MarioPart.v -- one spawn_particle, run by Mario's object on a row of      *)
(* sParticleTypes (MarioTurn's hole Hpart), by the table walk of SpawnHold.  *)
(*   ptab        spawn_particle over LinkWalk.ltab; in the running slot it   *)
(*               stores to raw word 22 (224..228) only: PW                   *)
(*   part_step   what it keeps: the next spawn's premise SpW, OtherKeep.Hk,  *)
(*               every cell of his own slot in PW, the lists (LSR), the      *)
(*               graphics pool's end (GFP), and any global not in xgl/skipl  *)
(*   part_sd     the surface half, SDk and SurfMore.SM                       *)
(* The script argument must be in LinkWalk.bset (ROWA): ParticleBits.        *)
(* wave_rows says every row but the two of `waves' is.  NOT here: reading    *)
(* the row out of memory (TabDef.TABS is in SpW), and H itself: OtherKeep.   *)
(* hold_same asks that Mario is not the running slot.                        *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require object_helpers object_list_processor area surface_load level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn TabDef LinkWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require OtherKeep SurfMore ListRel.
Import ListNotations.
Local Open Scope Z_scope.

Definition PW : list (Z * Z) := [(16, 96); (104, 224); (228, 608)].
Lemma PW_ok : forallb (fun r => ((16 <=? fst r) && (snd r <=? 96)) || ((104 <=? fst r) && (snd r <=? 608))) PW = true.
Proof. reflexivity. Qed.
Definition SPP : ident := object_list_processor._spawn_particle.
(* the bodies it needs: the spawn is a leaf *)
Definition ptab : list (ident * nat * list ak) := [(object_helpers._obj_copy_pos_and_angle, 21%nat, [fr1; any]); (object_helpers._obj_copy_pos, 21%nat, [fr1; any]); (object_helpers._obj_copy_angle, 21%nat, [fr1; any])].
Definition pidx : nat := Eval vm_compute in
  match find (fun i => match s_body SPP i with Some _ => true | None => false end) (seq 0 60) with Some i => i | None => 99%nat end.
Definition ptab1 : list (ident * nat * list ak) := (SPP, pidx, [any; any; AB]) :: ptab.
Lemma ptab_ok : forallb (w_ent_ok PW (tof ptab1)) ptab1 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ptab_find : a_find SPP (tof ptab1) = Some [any; any; AB].
Proof. vm_compute. reflexivity. Qed.

Section PART.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool gB la fl bpg gol PB : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Variable rs : list (list Z).
Notation SPW := (SpW lp pool gB la fl gol k0 rs).
Notation WR m := (WRel lp pool k0 (Mem.nextblock m) (trk k0 rs) PW m).
(* the script of the row *)
Definition ROWA (vs : list val) : Prop := exists a b s bs, vs = [a; b; Vptr bs Ptrofs.zero] /\ In s bset /\ Genv.find_symbol G s = Some bs.

Theorem part_walk : forall bf fd m vs t m' vr, Genv.find_symbol G SPP = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  SPW m -> ROWA vs -> eval_funcall function_entry2 G m fd vs t m' vr ->
  WInv lp pool gB la fl gol k0 (Mem.nextblock m) (trk k0 rs) (nth 9 rs []) (nth 4 rs []) m' /\ WR m m'.
Proof.
  intros bf fd m vs t m' vr Sf Ff P (a & b & s & bs & -> & Is & Ss) Ev.
  destruct (tof_sem lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) (trk k0 rs) _ _ (trk0 k0 rs) PW PW_ok ptab1 ptab_ok SPP _ ptab_find bf fd Sf Ff
    m _ t m' vr Ev ltac:(constructor; [ exact I | constructor; [ exact I | constructor; [ exists s, bs; auto | constructor ] ] ]) (proj2 P)) as (I' & R & _).
  exact (conj I' R).
Qed.
Theorem part_step : forall m0 bf fd m vs t m' vr, OW.rings m0 pool la = Some rs -> Genv.find_symbol G SPP = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  SPW m -> ROWA vs -> eval_funcall function_entry2 G m fd vs t m' vr ->
  SPW m' /\ OtherKeep.Hk lp pool la PB no so rs k0 m m' /\ ListRel.LSR G k0 m m' /\ GFP lp m'
  /\ (forall ch d v, (exists r, In r PW /\ fst r <= d /\ d + size_chunk ch <= snd r) -> Mem.load ch m pool (k0 * OW.OSZ + d) = Some v -> Mem.load ch m' pool (k0 * OW.OSZ + d) = Some v)
  /\ (forall ch g b z v, Genv.find_symbol G g = Some b -> ObjSelf.mem_i g (level_update._gMarioStates :: xgl ++ skipl) = false -> Mem.load ch m b z = Some v -> Mem.load ch m' b z = Some v).
Proof.
  intros m0 bf fd m vs t m' vr Vr Sf Ff P A Ev. destruct (part_walk bf fd m vs t m' vr Sf Ff P A Ev) as (I' & R).
  split; [ exact (spw_back lp pool gB la fl gol k0 rs m' _ I' (proj1 P)) | ].
  split; [ exact (keep_hk lp pool gB la fl gol PB no so Hp k0 rs m0 Vr PW m m' P I' R) | ].
  split; [ exact (proj2 (proj2 R)) | split; [ exact (proj2 (proj2 (j_m _ _ _ _ _ _ _ _ _ _ _ _ I'))) | split ] ].
  - intros ch d v D L. exact (keep_ld lp pool gB la fl gol Hp k0 rs PW m m' ch d v P R D L).
  - intros ch g b z v Sg E L. exact (keep_gl lp pool Hp k0 rs PW m m' ch g b z v R Sg E L).
Qed.
Theorem part_sd : forall bnp bsp bna bsa bdp lo, Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Genv.find_symbol G surface_load._sSurfacePool = Some bsp ->
  Genv.find_symbol G surface_load._gSurfaceNodesAllocated = Some bna -> Genv.find_symbol G surface_load._gSurfacesAllocated = Some bsa ->
  Genv.find_symbol G surface_load._gDynamicSurfacePartition = Some bdp -> OW.pool_lay no so ->
  forall bf fd m vs t m' vr n a, Genv.find_symbol G SPP = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  SPW m -> ROWA vs -> eval_funcall function_entry2 G m fd vs t m' vr -> 2908 <= lo -> lo <= n <= 7000 -> 0 <= a <= 2300 ->
  SurfObj.lst G PB no so bnp bsp bna bsa bdp lo m n a ->
  SurfObj.lst G PB no so bnp bsp bna bsa bdp lo m' n a /\ OtherKeep.SDk lp pool k0 m m' /\ forall obj, SurfMore.SM G obj m m'.
Proof.
  intros bnp bsp bna bsa bdp lo S1 S2 S3 S4 S5 LY bf fd m vs t m' vr n a Sf Ff P A Ev B0 B1 B2 L.
  destruct (part_walk bf fd m vs t m' vr Sf Ff P A Ev) as (_ & R).
  exact (keep_sd lp pool PB no so Hp Gl k0 rs bnp bsp bna bsa bdp lo S1 S2 S3 S4 S5 LY PW m m' n a B0 R B1 B2 L).
Qed.
End PART.
