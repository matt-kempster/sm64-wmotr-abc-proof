(* ======================================================================= *)
(* MarioLoop.v -- the particle table's loop, run by Mario's own slot km, as  *)
(* one stage of MarioTurn (its P3), seen from the memory m0 after the copy.  *)
(*   PQ          what each spawn keeps: SpW (the next spawn's premise), Hk,  *)
(*               his own cells but raw 22 and 27, the lists, the graphics    *)
(*               pool's end, the surface half and the pool's layout         *)
(*   pq_row      one row whose script is in LinkWalk.bset                    *)
(*   pq_hold     H at m0 gives H at any later PQ memory (MarioKeep)          *)
(* pq_row's last premise is TRUE for 16 of the 18 rows (ParticleBits.        *)
(* wave_rows).  For the water splash and the plunge bubble it is open: their *)
(* scripts must go back into bset and ObjLists.calm (then it is by           *)
(* computation), which needs spawn_water_droplet walked by hand.             *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require object_list_processor area surface_load level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn TabDef LinkWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require OtherKeep SurfMore ListRel LidHold LidView LidPlace LidUpd ParticleBits MarioTurn MarioRow MarioPart MarioKeep.
Import ListNotations.
Local Open Scope Z_scope.

(* a load inside Dk is inside one of PW's ranges *)
Lemma dk_pw : forall ch d, (forall i, d <= i < d + size_chunk ch -> LidUpd.Dk i) -> exists r, In r MarioPart.PW /\ fst r <= d /\ d + size_chunk ch <= snd r.
Proof.
  intros ch d H. pose proof (size_chunk_pos ch) as P. pose proof (H d ltac:(lia)) as A. pose proof (H (d + size_chunk ch - 1) ltac:(lia)) as B. unfold LidUpd.Dk in A, B.
  assert (C : ~ (d <= 96 < d + size_chunk ch)) by (intros Q; pose proof (H 96 Q) as X; unfold LidUpd.Dk in X; lia).
  assert (D : ~ (d <= 224 < d + size_chunk ch)) by (intros Q; pose proof (H 224 Q) as X; unfold LidUpd.Dk in X; lia).
  destruct (Z_lt_le_dec d 96); [ exists (16, 96) | destruct (Z_lt_le_dec d 224); [ exists (104, 224) | exists (228, 608) ] ]; (split; [ unfold MarioPart.PW; cbn [In]; tauto | cbn [fst snd]; lia ]).
Qed.

Section LOOP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool gB la fl bpg gol gmo PB : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variable km : Z.
Hypothesis Hkm : 0 <= km < OW.NSLOT.
Variable rs : list (list Z).
Variables bnp bsp bna bsa bdp : block.
Hypothesis S1 : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis S2 : Genv.find_symbol G surface_load._sSurfacePool = Some bsp.
Hypothesis S3 : Genv.find_symbol G surface_load._gSurfaceNodesAllocated = Some bna.
Hypothesis S4 : Genv.find_symbol G surface_load._gSurfacesAllocated = Some bsa.
Hypothesis S5 : Genv.find_symbol G surface_load._gDynamicSurfacePartition = Some bdp.
Hypothesis LY : OW.pool_lay no so.
Variables lo n a : Z.
Hypothesis Lo : 2908 <= lo.
Hypothesis Rn : lo <= n <= 7000.
Hypothesis Ra : 0 <= a <= 2300.
Variable m0 : mem.
Hypothesis Vr : OW.rings m0 pool la = Some rs.
Notation SPW := (SpW lp pool gB la fl gol km rs).
Notation LST := (SurfObj.lst G PB no so bnp bsp bna bsa bdp lo).
Notation KD := (LidUpd.KDg pool km LidUpd.Dk).
Notation HK := (OtherKeep.Hk lp pool la PB no so rs km).
Notation SDk := (OtherKeep.SDk lp pool km).

Record PQ (m : mem) : Prop := {
  pq_s : SPW m;
  pq_k : HK m0 m;
  pq_o : KD m0 m;
  pq_l : ListRel.LSR G km m0 m;
  pq_g : GFP lp m;
  pq_t : LST m n a;
  pq_d : SDk m0 m }.
Lemma sdk_t : forall x y z, SDk x y -> SDk y z -> SDk x z.
Proof.
  intros x y z (A1 & A2 & A3) (B1 & B2 & B3). split; [ auto | split; [ | exact (SurfMore.sm_t _ _ _ _ _ A3 B3) ] ]. intros k Hk N O. exact (B2 k Hk N (A2 k Hk N O)).
Qed.
Lemma sdk_r : forall x, SDk x x.
Proof. intros x. split; [ auto | split; [ auto | constructor; auto ] ]. Qed.
Lemma pq_0 : SPW m0 -> GFP lp m0 -> LST m0 n a -> PQ m0.
Proof.
  intros A B C. constructor; [ exact A | exact (OtherKeep.hk_refl lp pool la PB no so rs km m0 Vr) | intros ch d x _ L; exact L | exact (ListRel.lsr_refl _ _ m0) | exact B | exact C | exact (sdk_r m0) ].
Qed.
Theorem pq_step : forall bf fd m vs t m' vr, Genv.find_symbol G MarioPart.SPP = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  PQ m -> MarioPart.ROWA lp vs -> eval_funcall function_entry2 G m fd vs t m' vr -> PQ m'.
Proof.
  intros bf fd m vs t m' vr Sf Ff [A B C D E F I] R Ev.
  destruct (MarioPart.part_step lp H12 Hsq pool gB la fl bpg gol PB no so Hp HgB Hl Hf Hb Hgl km Hkm rs m0 bf fd m vs t m' vr Vr Sf Ff A R Ev) as (A' & B' & D' & E' & C' & _).
  destruct (MarioPart.part_sd lp H12 Hsq pool gB la fl bpg gol PB no so Hp HgB Hl Hf Hb Hgl Gl km Hkm rs bnp bsp bna bsa bdp lo S1 S2 S3 S4 S5 LY bf fd m vs t m' vr n a Sf Ff A R Ev Lo Rn Ra F) as (F' & I' & _).
  constructor; [ exact A' | exact (OtherKeep.hk_t _ _ _ _ _ _ _ _ _ _ _ B B') | | exact (ListRel.lsr_trans _ _ _ _ _ D D') | exact E' | exact F' | exact (sdk_t _ _ _ I I') ].
  intros ch d x W L. exact (C' ch d x (dk_pw ch d W) (C ch d x W L)).
Qed.
Lemma pq_tabs : forall m, PQ m -> TABS G m.
Proof. intros m P. pose proof (j_l _ _ _ _ _ _ _ _ _ _ _ _ (proj2 (pq_s m P))) as L. eapply LinkWalk.i_tb. exact L. Qed.
(* the two holes of MarioTurn at P3 := PQ *)
Hypothesis Hcm : forall id co, (prog_comp_env OLP.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Theorem pq_flag : forall le m i v, PQ m -> 0 <= i <= MarioTurn.NI -> le ! OLP._i = Some (Vint (Int.repr i)) -> MarioTurn.FLG G le m v -> v <> Vint Int.zero -> i < MarioTurn.NI.
Proof. intros le m i v P. exact (MarioRow.flag_lt G Hcm le m i v (pq_tabs m P)). Qed.
Theorem pq_row : forall bf fd m vs t m' vr, Genv.find_symbol G OLP._spawn_particle = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  PQ m -> MarioTurn.ROW G m vs -> eval_funcall function_entry2 G m fd vs t m' vr ->
  (forall x y s bs, vs = [x; y; Vptr bs Ptrofs.zero] -> In s (map snd ParticleBits.TAB) -> Genv.find_symbol G s = Some bs -> In s bset) -> PQ m'.
Proof.
  intros bf fd m vs t m' vr Sf Ff P R Ev B. destruct (MarioRow.row_of G Hcm m vs (pq_tabs m P) R) as (x & y & s & bs & E & Is & Ss).
  apply (pq_step bf fd m vs t m' vr Sf Ff P); [ | exact Ev ]. exists x, y, s, bs. exact (conj E (conj (B x y s bs E Is Ss) Ss)).
Qed.
(* H at the start of the loop is H after it *)
Theorem pq_hold : (forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m0 pool (j * OW.OSZ + OW.O_CMD) = Some (Vptr b o)) ->
  In km (nth 0 rs []) -> Mem.load Mint32 m0 gmo 0 = Some (OW.slot_v pool km) -> LidView.cam_ok lp PB no so m0 -> ~ In km (nth 9 rs []) ->
  OW.runs G pool m0 km OW.LIDS = false -> OW.runs G pool m0 km LidHold.BUDS = false ->
  (exists b o, Mem.load Mint32 m0 pool (km * OW.OSZ + OW.O_CMD) = Some (Vptr b o)) ->
  LidPlace.holdp G m0 -> forall m, PQ m -> LidPlace.holdp G m /\ OtherKeep.same_scr pool km m0 m.
Proof.
  intros Vc Mi Ml Vk N9 Nl Nb (b & o & Lc) H m P.
  assert (S : OtherKeep.same_scr pool km m0 m).
  { exists b, o, o. split; [ exact Lc | ]. apply (pq_o m P Mint32 OW.O_CMD); [ | exact Lc ]. intros i Hi. unfold LidUpd.Dk. change OW.O_CMD with 460 in Hi. cbn [size_chunk] in Hi. lia. }
  split; [ | exact S ].
  exact (MarioKeep.hold_same_m lp pool la gmo PB no so Hp Hl Hmo Gl rs km m0 Vr Vc Mi Ml Vk N9 Nl Nb m (pq_k m P) (MarioKeep.dk_dm _ _ _ _ (pq_o m P)) S (pq_d m P) H).
Qed.
End LOOP.
