(* SpawnerTurn.v -- TurnRow.turn_nt at bhvHidden1UpInPoleSpawner: the whole update of the hidden 1-Up's spawner.               *)
(* SinkTurn runs the update.  The native gives a child whose height the invariant pins (KidPin.pin_step) and two plain ones;     *)
(* the child of a spawner at -8191 or above is at -9000 or above (ChildLow.brt_y).                                               *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario behavior_data obj_behaviors object_helpers math_util area spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjStep ObjFamily ObjPhase ObjLoop ObjLists BhvStep ClearKeep FpuFloor SurfXf SurfVerts HoldFrame NonTerWalk TurnRow BuddyFit PollKeep ObjCensus SlotUpd FieldWinCensus ObjFlags.
From SM64.Proofs.WMotRRequiresA Require SpawnOw SpawnNv SpawnRow PostKeep ObjCreate ObjCopy ObjOrigin ObjMake ObjAlloc NativeSpawn.
From SM64.Proofs.WMotRRequiresA Require SinkSwap SinkPick SinkTurn FreshFlt KidPin SpawnerRun.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Notation HS := ObjWorld.H1SP.
Notation SLP := obj_behaviors._bhv_1up_hidden_in_pole_spawner_loop.
Notation KID := behavior_data._bhvHidden1UpInPole.
Notation TRG := behavior_data._bhvHidden1UpInPoleTrigger.

(* ---- 1. the script, word by word ---- *)
Definition chk (msk : int) (st : vst) : bool :=
  match succs st with Some l => forallb (fun x => Pos.eqb (v_s x) HS) l | None => true end
  && match word_at HS (v_i st) with
     | Some w => let op := Z.shiftr w 24 in
         existsb (Z.eqb op) [0; 8; 9; 12; 17]
         && (negb (op =? 12) || match nth_error (words HS) (v_i st + 1) with Some (Init_addrof f _) => Pos.eqb f SLP | _ => false end)
         && (negb (op =? 17) || ((byte2 w =? 1) && Int.eq (Int.and (BhvStep.u16_of w) msk) Int.zero))
     | None => true end.
Definition all_chk (tab : list vst) : bool := forallb (fun st => negb (Pos.eqb (v_s st) HS) || chk (ObjWorld.msk HS) st) tab.
Lemma tab_ok : all_chk vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma chk_at : forall tab st, all_chk tab = true -> In st tab -> v_s st = HS -> chk (ObjWorld.msk HS) st = true.
Proof. intros tab st A I E. pose proof (proj1 (forallb_forall _ _) A st I) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. exact Q. Qed.
Lemma suc : forall tab st l x, all_chk tab = true -> In st tab -> v_s st = HS -> succs st = Some l -> In x l -> v_s x = HS.
Proof.
  intros tab st l x A I E S Ix. pose proof (chk_at tab st A I E) as Q. unfold chk in Q. rewrite S in Q. apply andb_prop in Q as (Q & _).
  apply (proj1 (forallb_forall _ _)) with (x := x) in Q; [ | exact Ix ]. exact (proj1 (Pos.eqb_eq _ _) Q).
Qed.
Lemma wrd : forall tab st w, all_chk tab = true -> In st tab -> v_s st = HS -> word_at (v_s st) (v_i st) = Some w -> let op := Z.shiftr w 24 in
  In op [0; 8; 9; 12; 17]
  /\ (op = 12 -> forall f o, nth_error (words (v_s st)) (v_i st + 1) = Some (Init_addrof f o) -> f = SLP)
  /\ (op = 17 -> byte2 w = 1 /\ Int.and (BhvStep.u16_of w) (ObjWorld.msk HS) = Int.zero).
Proof.
  intros tab st w A I E W op. pose proof (chk_at tab st A I E) as Q. rewrite E in *. unfold chk in Q. rewrite W in Q. fold op in Q. cbv zeta in Q.
  apply andb_prop in Q as (_ & Q). apply andb_prop in Q as (Q & Q6). apply andb_prop in Q as (Q1 & Q4).
  assert (T : forall b c : bool, negb b || c = true -> b = true -> c = true) by (intros [|] c H1 H2; [ exact H1 | discriminate H2 ]).
  split; [ apply existsb_exists in Q1 as (x & Ix & Ex); apply Z.eqb_eq in Ex; subst x; exact Ix | ].
  split; [ intros H f o N; apply Z.eqb_eq in H; pose proof (T _ _ Q4 H) as R; rewrite N in R; exact (proj1 (Pos.eqb_eq _ _) R) | ].
  intros H. apply Z.eqb_eq in H. pose proof (T _ _ Q6 H) as R. apply andb_prop in R as (R1 & R2). split; [ apply Z.eqb_eq; exact R1 | exact (Int.same_if_eq _ _ R2) ].
Qed.
Lemma pick_b : exists w, word_at (SinkPick.pick HS) 0 = Some w /\ Z.shiftr w 24 = 0.
Proof. eexists. split; [ vm_compute; reflexivity | reflexivity ]. Qed.
Lemma novel : ~ In HS ObjWorld.vel_ids.
Proof. unfold ObjWorld.vel_ids. cbn [In]. intros [E | [E | [E | []]]]; discriminate E. Qed.
Lemma hs_flg : In HS ObjWorld.flg_ids. Proof. apply ObjFamily.memi_in. vm_compute. reflexivity. Qed.
Lemma hs_sink : In HS ObjWorld.sink_ids. Proof. apply ObjFamily.memi_in. vm_compute. reflexivity. Qed.
Lemma dm_slp : (prog_defmap (Ctypes.program_of_program obj_behaviors.prog)) ! SLP = Some (Gfun (Ctypes.Internal obj_behaviors.f_bhv_1up_hidden_in_pole_spawner_loop)).
Proof. vm_compute. reflexivity. Qed.

(* ---- 2. the two children ---- *)
(* a child and the stand-in took_ghost_w lists: over variable tables (docs/coq-traps.md) *)
Definition kid_b (sp nm lv l12 pb bh p1 p9 cfs : list ident) (tab : list vst) (c s : ident) (w : int) : bool :=
  let i := ObjMake.bhv_list w in
  ((0 <=? i) && (i <? 13) && negb (i =? 4) && negb (i =? 5) && negb (i =? 10) && negb (i =? 9) && negb (i =? 11))
  && forallb negb [ObjFamily.memi s sp; ObjFamily.memi s nm; ObjFamily.memi c sp; ObjFamily.memi c nm; ObjFamily.memi c p9; ObjFamily.memi s cfs; ObjFamily.memi s p1]
  && (ObjFamily.memi c lv && ObjFamily.memi s lv && ObjFamily.memi c bh && ObjFamily.memi s bh)
  && (Bool.eqb (ObjFamily.memi c l12) (ObjFamily.memi s l12) && Bool.eqb (ObjFamily.memi c pb) (ObjFamily.memi s pb) && (negb (i =? 12) || ObjFamily.memi s l12))
  && (existsb (SinkPick.at0 c) tab && existsb (SinkPick.at0 s) tab).
