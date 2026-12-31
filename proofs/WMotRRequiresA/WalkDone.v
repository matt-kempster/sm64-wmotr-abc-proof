(* WalkDone.v -- the whole updates of the walking 1-Up, the pole 1-Up and the wing cap keep the invariant; the height each needs at the start is ObjWorld.sink_at's. *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Clight Memory Globalenvs.
From SM64.Generated Require object_list_processor level_update mario behavior_data.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjFamily ObjLists NonTerWalk TurnRow ClearKeep FpuFloor ChildLow MoveCalc WalkTurn WalkNat UpTurn PoleUp CapSet.
Import ListNotations.
Local Open Scope Z_scope.
Notation WK := behavior_data._bhv1UpWalking.
Local Transparent Float32.cmp Float32.of_int.
Lemma low_to : forall s y, s <> ObjWorld.H1SP -> ObjWorld.low_ok s y = true -> MoveCalc.low y.
Proof.
  intros s y N H. unfold ObjWorld.low_ok, ObjWorld.sink_lo in H. rewrite (proj2 (Pos.eqb_neq _ _) N) in H. apply andb_prop in H as (F & H). split; [ exact F | ].
  destruct (of_int_val (Int.repr (-8192))) as (V & Fz). { change (Int.signed (Int.repr (-8192))) with (-8192)%Z. apply Rabs_le. lra. }
  pose proof (cmp_ge_true _ _ F Fz H) as L. rewrite V in L. change (Int.signed (Int.repr (-8192))) with (-8192)%Z in L. lra.
Qed.
Section D.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
(* a listed 1-Up or wing cap stands at a finite height, -8192 or above *)
Lemma y_low : forall s, In s ObjWorld.sink_ids -> s <> ObjWorld.WSPL -> s <> ObjWorld.H1SP -> TurnRow.at_syms lp (fun pool la => forall L k m,
  NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m -> NonTerWalk.at_turn lp pool la m L k s ->
  exists y, Mem.load Mfloat32 m pool (k * ObjWorld.OSZ + 164) = Some (Vsingle y) /\ MoveCalc.low y).
Proof using Type.
  intros s Is N1 N2 pool la Hp Hl L k m (HP & _) ((rs & R & Ik) & Run & _).
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 HP))))) as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & S1 & S2 & _ & _ & _ & _ & _ & W).
  rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. pose proof (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. rewrite R in R1. injection R1 as <-.
  assert (Ic : In k (concat rs)) by (apply in_concat; exists (nth L rs []); split; [ destruct (nth_in_or_default L rs []) as [Hn | E]; [ exact Hn | rewrite E in Ik; destruct Ik ] | exact Ik ]).
  destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 (ObjWorld.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ W) k Ic))))) s Is N1 Run) as (y & Ly & Lo).
  exists y. split; [ exact Ly | exact (low_to s y N2 Lo) ].
Qed.
Theorem walk_turn : TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k WK -> NonTerWalk.cou lp m m' ->
  @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All.
  refine (WalkNat.walk_turn lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq _). intros pool la Hp Hl L k m _ F T.
  refine (y_low WK WalkTurn.wk_sink WalkTurn.wk_ne _ pool la Hp Hl L k m F T). intros E. vm_compute in E. discriminate E.
Qed.
Notation PK := behavior_data._bhvHidden1UpInPole.
Theorem pole_turn : TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k PK -> NonTerWalk.cou lp m m' ->
  @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All.
  refine (PoleUp.pole_turn lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq _). intros pool la Hp Hl L k m _ F T.
  refine (y_low PK _ _ _ pool la Hp Hl L k m F T).
  - apply ObjFamily.memi_in. vm_compute. reflexivity.
  - intros E. vm_compute in E. discriminate E.
  - intros E. vm_compute in E. discriminate E.
Qed.
Notation CK := behavior_data._bhvWingCap.
Theorem cap_turn : TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k CK -> NonTerWalk.cou lp m m' ->
  @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All.
  refine (CapSet.wing_turn lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq _). intros pool la Hp Hl L k m _ F T.
  refine (y_low CK _ _ _ pool la Hp Hl L k m F T).
  - apply ObjFamily.memi_in. vm_compute. reflexivity.
  - intros E. vm_compute in E. discriminate E.
  - intros E. vm_compute in E. discriminate E.
Qed.
End D.
