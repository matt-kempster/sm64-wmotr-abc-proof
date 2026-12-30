(* BuddyRow.v -- TurnRow.turn_nt at bhvBobombBuddyOpensCannon (the pink Bob-omb Buddy's whole update).      *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Clight ClightBigstep Memory Globalenvs.
From SM64.Generated Require level_update mario behavior_data.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked SpawnInit.
From SM64.Proofs.WMotRRequiresA Require FpuValue FpuFloor ObjWorld BuddyPc TurnRow NonTerWalk ObjLists ClearKeep.
Import ListNotations.
Local Open Scope Z_scope.
Notation BUDS := behavior_data._bhvBobombBuddyOpensCannon.
Lemma bud_ring : forallb (fun L => implb (existsb (Pos.eqb BUDS) (NonTerWalk.scripts L)) (Nat.eqb L 4)) ObjLists.nt_rings = true.
Proof. vm_compute. reflexivity. Qed.
Section ROW.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis SV : FpuValue.sqrtf_value.
Hypothesis SS : FpuFloor.sqrtf_spec.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Theorem buddy_turn_nt : TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k BUDS -> NonTerWalk.cou lp m m' ->
  @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All.
  intros pool la Hp Hl L k m m' HL (A & (Hh & Mo & Bp & Be & _)) (T1 & T2 & T3 & T4) (t & vr & Ev).
  pose proof (proj1 (forallb_forall _ _) bud_ring L HL) as Q. cbv beta in Q.
  assert (E0 : existsb (Pos.eqb BUDS) (NonTerWalk.scripts L) = true) by (apply existsb_exists; exists BUDS; split; [ exact T3 | apply Pos.eqb_refl ]).
  rewrite E0 in Q. apply Nat.eqb_eq in Q. subst L.
  exact (BuddyPc.buddy_pc lp H12 SV SS bm bc oc0 SafeB Hsyms Hbm Hbc pool la k m t m' vr Hp Hl A (proj1 (proj1 Hh)) Mo Bp Be (conj T1 (conj T2 T4)) Ev).
Qed.
End ROW.
