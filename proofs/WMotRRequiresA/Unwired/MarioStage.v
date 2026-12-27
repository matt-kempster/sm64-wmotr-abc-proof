(* ======================================================================= *)
(* MarioStage.v -- toward the two stages of MarioCou (its header).           *)
(*   copy_view   the copy, on the view: from holdv, nod0, lead before it,   *)
(*               what CopyHold.copy_hold asks of an unlocked level (its U)   *)
(*               and weq, nod0, lead after it: the stage Sn1's view facts.   *)
(*               Asked: only that the state's x is in the box (e_box)       *)
(*   part_lk     one particle spawn leaves the surface pools and the         *)
(*               loader's globals alone (SurfSame.LK)                       *)
(*   part_sf     so SF from the memory after the copy, SO there (SurfSo):    *)
(*               obj_w is not asked in the middle of the turn                *)
(* NEXT (not done), the stages with these:                                   *)
(*   after execute_mario_action, named (Hema: hold, more; Hemb: the rest):   *)
(*     H5 Sn1, KB, SpW, GFP, LST, SO, BW, cam_ok, off_pool, bstill, e_box    *)
(*   raw word 27: OtherKeep / CoinHold.own_hk, own_lk, SpawnHold.spw_own,    *)
(*     and NonTerTurn's t_ lemmas; lists_ok by ObjLists.lists_g_same, not    *)
(*     t_lists (it asks obj_w after the step)                               *)
(*   the copy: the same, but its view changes: CopyHold.copy_hold with       *)
(*     copy_view.  `more' and the pins at the new view are still to write    *)
(*   the end: keep_h5 asks obj_w after the turn, which Hmario_turn does not  *)
(*     give: it must also assume An m', as Hother_turn does (NonTerWalk.one  *)
(*     has it)                                                              *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require object_list_processor area surface_load level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn TabDef LinkWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidHold HoldFrame HoldSame MarioHold MarioPart CoinHold SurfSame SurfSo.
Import ListNotations.
Local Open Scope Z_scope.
Module LH := LidHold.
Module HF := HoldFrame.

(* ---- 1. on the view ---- *)
Definition cop (v : LH.view) : LH.view := MarioHold.mput v (LH.v_act v) (LH.v_st v) (LH.v_sx v) (LH.v_sz v) (LH.v_sx v) (LH.v_sz v) (LH.v_time v) (LH.v_buds v).
Local Transparent Float32.cmp Float32.compare.
Definition nn (x : float32) : Prop := Float32.cmp Ceq x x = true.
Lemma nn_bc : forall x c, Binary.Bcompare 24 128 x x = Some c -> c = Eq.
Proof.
  intros x c H. destruct x as [s | s | s pl e | s m e b]; try discriminate H; try (destruct s; cbn in H; injection H as <-; reflexivity).
  rewrite Binary.Bcompare_correct in H by reflexivity. injection H as <-. apply Raux.Rcompare_Eq. reflexivity.
Qed.
Lemma nn_ok : forall x, (forall s pl e, x <> Binary.B754_nan 24 128 s pl e) -> nn x.
Proof.
  intros x N. unfold nn, Float32.cmp, Float32.compare, cmp_of_comparison. destruct (Binary.Bcompare 24 128 x x) as [c|] eqn:E; [ rewrite (nn_bc x c E); reflexivity | ].
  exfalso. destruct x as [s | s | s pl e | s m e b]; [ | destruct s | exact (N _ _ _ eq_refl) | ]; discriminate E.
Qed.
Lemma cmp_nn : forall c x y, c <> Cne -> Float32.cmp c x y = true -> nn x /\ nn y.
Proof.
  intros c x y Nc H. split; apply nn_ok; intros s pl e ->; unfold Float32.cmp, Float32.compare in H; [ | destruct x ]; destruct c; try discriminate H; exact (Nc eq_refl).
Qed.
Lemma btw_nn : forall a b x, LH.btw a b x = true -> nn x.
Proof. intros a b x H. apply andb_prop in H as (H & _). exact (proj2 (cmp_nn Cle _ _ ltac:(discriminate) H)). Qed.
Lemma cop_nn : forall v, HF.gate (cop v) = true -> nn (LH.v_sx v) /\ nn (LH.v_sz v).
Proof.
  intros v H. unfold HF.gate in H. apply orb_true_iff in H as [H | H].
  - unfold LH.near in H. cbn [cop MarioHold.mput LH.v_ox LH.v_oz] in H. apply andb_prop in H as (A & B). exact (conj (btw_nn _ _ _ A) (btw_nn _ _ _ B)).
  - apply andb_prop in H as (H & _). apply andb_prop in H as (H & _). unfold LH.entry, LH.feq in H. cbn [cop MarioHold.mput LH.v_ox LH.v_oz] in H.
    apply andb_prop in H as (H & B). apply andb_prop in H as (_ & A). exact (conj (proj1 (cmp_nn Ceq _ _ ltac:(discriminate) A)) (proj1 (cmp_nn Ceq _ _ ltac:(discriminate) B))).
Qed.
(* what the view must know of the state's x after his action: in an unlocked level it did not move him out of the box *)
Definition e_box (v : LH.view) : Prop := LH.v_unl v = true -> LH.v_lids v <> [] -> LH.talk v = false -> LH.btw (-2000) 2000 (LH.v_sx v) = true.
Lemma held_talk : forall v, LH.held v = true -> LH.talk v = true.
Proof.
  intros v H. unfold LH.held in H. repeat (apply andb_prop in H as (H & ?)). unfold LH.talk. rewrite H.
  match goal with E : (LH.v_st v =? 8) = true |- _ => apply Z.eqb_eq in E; rewrite E end.
  repeat match goal with E : LH.near _ _ = true |- _ => rewrite E; clear E end. rewrite orb_true_r. reflexivity.
Qed.
Lemma cop_gone : forall v, LH.holdv v = true -> HF.nod0 v = true -> LH.v_unl v = true -> LH.talk v = false -> forall l, In l (LH.v_lids v) -> LH.gone l = true /\ LH.box v = true.
Proof.
  intros v H N U T l I. pose proof (LH.holdv_lid v l H I) as Q. unfold LH.lid_ok in Q. rewrite U in Q.
  unfold HF.nod0 in N. rewrite U in N. pose proof (proj1 (forallb_forall _ _) N l I) as D. cbv beta in D. apply negb_true_iff in D. rewrite D in Q. cbn [orb] in Q.
  apply orb_true_iff in Q as [Q | Q]; [ exact (andb_prop _ _ Q) | ]. apply andb_prop in Q as (Q & _). apply held_talk in Q. congruence.
Qed.
Theorem copy_view : forall v, LH.holdv v = true -> HF.nod0 v = true -> HF.lead v = true -> e_box v ->
  (LH.v_unl v = true -> LH.v_lids v <> [] -> LH.talk v = false -> (forall l, In l (LH.v_lids v) -> LH.gone l = true) /\ LH.box v = true /\ LH.btw (-2000) 2000 (LH.v_sx v) = true)
  /\ HF.weq (cop v) = true /\ HF.nod0 (cop v) = true /\ HF.lead (cop v) = true.
Proof.
  intros v H N L B. split; [ | split; [ | split; [ | exact L ] ] ].
  - intros U Ne T. pose proof (cop_gone v H N U T) as Q. split; [ intros l I; exact (proj1 (Q l I)) | split; [ | exact (B U Ne T) ] ].
    destruct (LH.v_lids v) as [| l r]; [ destruct (Ne eq_refl) | exact (proj2 (Q l (or_introl eq_refl))) ].
  - unfold HF.weq. destruct (HF.gate (cop v)) eqn:E; [ | reflexivity ]. destruct (cop_nn v E) as (A & C). cbn [implb cop MarioHold.mput LH.v_sx LH.v_sz LH.v_ox LH.v_oz]. rewrite A, C. reflexivity.
  - unfold HF.nod0. change (LH.v_unl (cop v)) with (LH.v_unl v). change (LH.v_lids (cop v)) with (LH.v_lids v). destruct (LH.v_unl v) eqn:U; [ | reflexivity ]. cbn [negb orb].
    apply forallb_forall. intros l I. apply negb_true_iff. unfold LH.d0. destruct (LH.talk v) eqn:T.
    + assert (E : LH.entry (cop v) = false).
      { unfold LH.entry. cbn [cop MarioHold.mput LH.v_act]. destruct (Z.eqb_spec (LH.v_act v) 6450) as [Q | _]; [ | reflexivity ].
        unfold LH.talk in T. rewrite Q in T. discriminate T. }
      rewrite E, !andb_false_r. reflexivity.
    + destruct (cop_gone v H N U T l I) as (Q & _). unfold LH.gone in Q. apply andb_prop in Q as (Q & _). apply negb_true_iff in Q. rewrite Q, !andb_false_r. reflexivity.
Qed.

(* ---- 2. the particle loop and the surfaces ---- *)
Section PLK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool gB la fl bpg gol PB bnp : block.
Variables no : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Variable km : Z.
Hypothesis Hkm : 0 <= km < OW.NSLOT.
Variable rs : list (list Z).
Notation SPW := (SpW lp pool gB la fl gol km rs).
Notation LK := (SurfSame.LK lp PB no).
Theorem part_lk : forall bf fd m vs t m' vr, Genv.find_symbol G MarioPart.SPP = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  SPW m -> Mem.valid_block m PB -> MarioPart.ROWA lp vs -> eval_funcall function_entry2 G m fd vs t m' vr -> LK m m'.
Proof.
  intros bf fd m vs t m' vr Sf Ff P Vb R Ev.
  destruct (MarioPart.part_walk lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl km Hkm rs bf fd m vs t m' vr Sf Ff P R Ev) as (_ & W).
  eapply (CoinHold.ap_lk lp); [ .. | exact (fsk_apart lp PB Gl) | apply Ple_refl | exact (wrel_fr lp pool Hp km rs _ m m' W) ]; first [ eassumption | exact (proj1 P) ].
Qed.
(* the surface facts' step from the memory m0 the loop starts in *)
Theorem part_sf : forall m0 m, SurfSo.SO lp m0 -> Mem.load Mint32 m0 bnp 0 = Some (Vptr PB no) -> LK m0 m -> HoldSame.SF lp m0 m.
Proof. exact (SurfSo.so_sf lp PB no bnp Snp). Qed.
End PLK.
