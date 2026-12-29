(* MarioCall.v -- MarioCopyOw.RVK, from what MarioCouV.HupdV hands over: the script machine's state at the call, and curBhvCommand (@460) unwritten since the frame's start *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Events Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require level_update object_list_processor behavior_script area surface_load behavior_data debug mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve AGates SpawnInit MWFReal NoAImpliesNoFlyLinked HeightInvariant.
From SM64.Proofs Require Import FrameCalls FrameSplit.
From SM64.Proofs Require OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA Require AudioInv DmaContent ObjWorld ObjRing ObjLoop ObjStep SurfXf BhvVM BhvStep ClearKeep CollSlots MarioFoot FfKeepCheck RenderKeep MvClass FrameRun.
From SM64.Proofs.WMotRRequiresA Require ListRel NonTerTurn NonTerWalk MarioRaw MarioCopy MarioTurn MarioEnd CopyHold SlotUpd LidReal FfWorld SqrtIeee NvTab EmaKeep EmaTurn EmaCall.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import MarioSplice.
From SM64.Proofs.WMotRRequiresA.Unwired Require MarioRest MarioSurf MarioOwn.
Import ListNotations.
Local Open Scope Z_scope.
From SM64.Proofs.WMotRRequiresA.Unwired Require MarioCopyOw.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module MC := MarioCopyOw.
Set Default Timeout 120.
Notation MARIOS := OW.MARIOS.
Notation tab := BhvVM.vm_tab.
(* at the call his stack is as deep as it gets *)
Lemma deep : forallb (fun st => implb (Pos.eqb (BhvVM.v_s st) MARIOS && Nat.eqb (BhvVM.v_i st) 9)
  (forallb (fun s0 => implb (Pos.eqb (BhvVM.v_s s0) MARIOS) (Nat.leb (List.length (BhvVM.v_k s0)) (List.length (BhvVM.v_k st)))) tab)) tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma deep_at : forall t, forallb (fun st => implb (Pos.eqb (BhvVM.v_s st) MARIOS && Nat.eqb (BhvVM.v_i st) 9)
    (forallb (fun s0 => implb (Pos.eqb (BhvVM.v_s s0) MARIOS) (Nat.leb (List.length (BhvVM.v_k s0)) (List.length (BhvVM.v_k st)))) t)) t = true ->
  forall st s0, In st t -> In s0 t -> BhvVM.v_s st = MARIOS -> BhvVM.v_i st = 9%nat -> BhvVM.v_s s0 = MARIOS -> (List.length (BhvVM.v_k s0) <= List.length (BhvVM.v_k st))%nat.
Proof.
  intros t C st s0 I I0 E Ei E0. pose proof (proj1 (forallb_forall _ _) C st I) as Q. cbv beta in Q. rewrite E, Ei, Pos.eqb_refl in Q. cbn [andb Nat.eqb implb] in Q.
  pose proof (proj1 (forallb_forall _ _) Q s0 I0) as P. cbv beta in P. rewrite E0, Pos.eqb_refl in P. cbn [implb] in P. exact (proj1 (Nat.leb_le _ _) P).
Qed.
Section S.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop) (pool bcc : block) (k0 : Z).
Notation oo := (k0 * OW.OSZ).
Theorem rvk_call : forall m0 m st st1, In st tab -> BhvVM.v_s st = MARIOS -> BhvVM.v_i st = 9%nat -> BhvStep.vmc G bcc pool oo m st ->
  In st1 tab -> BhvVM.v_s st1 = MARIOS -> BhvStep.Vo lp pool oo m0 st1 -> Mem.load Mint32 m pool (oo + 460) = Mem.load Mint32 m0 pool (oo + 460) ->
  MC.RVK lp bm bc oc0 SafeB pool bcc k0 m0 m.
Proof.
  intros m0 m st st1 I Es Ei (_ & L2 & Fr) I1 Es1 V1 K st0 I0 Es0 _ d Hd.
  destruct Hd as [-> | [-> | (n & Rn & ->)]].
  - rewrite K. exact (MC.vo_words lp pool k0 m0 st1 I1 Es1 V1 460 (or_introl eq_refl)).
  - eexists. split; [ exact L2 | split; [ discriminate | exact Logic.I ] ].
  - pose proof (deep_at tab deep st st0 I I0 Es Ei Es0) as Dp.
    assert (Sc : forall b1, Genv.find_symbol G MARIOS = Some b1 -> BhvStep.scr_b lp b1) by (intros b1 S1; exists MARIOS; split; [ rewrite <- Es; exact (in_map _ _ _ I) | exact S1 ]).
    set (l := BhvVM.v_k st) in *. pose (j := (List.length l - 1 - Z.to_nat n)%nat).
    destruct (nth_error l j) as [f |] eqn:Nj; [ | exfalso; apply nth_error_None in Nj; unfold j in Nj; lia ].
    pose proof (Fr j f Nj) as Ff. replace (oo + OW.O_STK + 4 * (Z.of_nat (List.length l) - 1 - Z.of_nat j)) with (oo + (468 + 4 * n)) in Ff by (unfold OW.O_STK, j; lia).
    pose proof (proj1 (forallb_forall _ _) MC.mar_fr st I) as Q. cbv beta in Q. rewrite Es, Pos.eqb_refl in Q. cbn [implb] in Q.
    pose proof (proj1 (forallb_forall _ _) Q f (nth_error_In _ _ Nj)) as Qf. destruct f as [s1 i1 |]; cbn [OW.frame_ok] in Ff.
    + destruct Ff as (b1 & S1 & L). apply Pos.eqb_eq in Qf. subst s1. eexists. split; [ exact L | split; [ discriminate | exact (Sc _ S1) ] ].
    + destruct Ff as (c & L). eexists. split; [ exact L | split; [ discriminate | exact Logic.I ] ].
Qed.
End S.
