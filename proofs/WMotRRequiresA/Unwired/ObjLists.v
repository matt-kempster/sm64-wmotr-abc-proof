(* ======================================================================= *)
(* ObjLists.v -- which script a slot of each non-terrain ring can run.      *)
(* obj_w lets any live script sit in any ring; the per-object row of the    *)
(* non-terrain walk (NonTerWalk) needs the real game's fact:                *)
(*   lists_ok   ring 0 is Mario's slot alone; a slot of a ring L that       *)
(*              update_non_terrain_objects walks runs a calm script whose   *)
(*              own list (ObjCensus.list_of) is L                           *)
(*   calm       live, and none of the six in `waves'                        *)
(* The two waves are left out: 398 has no BEGIN (list 8) and runs only by a *)
(* CALL from bhvSmallWaterWave (list 12), so it would sit in the wrong ring. *)
(* Only bhvShallowWaterWave spawns that one, and no slot runs it (water_cut). *)
(* Four more are left out because only Mario's update could spawn them in   *)
(* WMotR (the boot state holds none: BuddyStart's check), in actions that   *)
(* are not in NoAActions.R_noA, which PhiW carries:                         *)
(*   bhvWaterSplash, bhvPlungeBubble   sParticleTypes, for the particle     *)
(*     bits PARTICLE_WATER_SPLASH / _PLUNGE_BUBBLE, set only by the         *)
(*     submerged actions and ACT_FALL_AFTER_STAR_GRAB                       *)
(*   bhvSmallParticle   only the plunge bubble's native spawns it           *)
(*   bhvNormalCap   mario_blow_off_cap (ACT_GETTING_BLOWN); init_mario only *)
(*     if the save file says the cap was lost in this level, which needs    *)
(*     the same action                                                      *)
(* So one open row owes them: NonTerWalk.Hmario_turn.                       *)
(* The slot's script is curBhvCommand's block.  cur_obj_set_behavior (coin  *)
(* code) writes `behavior' only, so it cannot break the clause.             *)
(*   vm_list    a script VM step from a calm script lands in a calm script  *)
(*              of the same list                                           *)
(*   lists_g_same a step that keeps the rings and those slots' script words   *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor behavior_data.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus BhvVM ObjRing ObjLoop RenderAnim.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module CM := OW.CM.

Definition waves : list ident := [behavior_data._bhvSmallWaterWave; behavior_data._bhvSmallWaterWave398;
  behavior_data._bhvWaterSplash; behavior_data._bhvPlungeBubble; behavior_data._bhvSmallParticle; behavior_data._bhvNormalCap].
Definition mem_i (x : ident) (l : list ident) : bool := existsb (Pos.eqb x) l.
Lemma mem_i_in : forall x l, mem_i x l = true <-> In x l.
Proof.
  intros x l. unfold mem_i. rewrite existsb_exists. split.
  - intros (y & Hy & E). apply Pos.eqb_eq in E. subst y. exact Hy.
  - intros H. exists x. split; [ exact H | apply Pos.eqb_refl ].
Qed.
Definition calm : list ident := filter (fun x => negb (mem_i x waves)) OW.live_bhvs.
(* the rings of update_non_terrain_objects, in its order *)
Definition nt_rings : list nat := [10; 0; 5; 4; 2; 6; 8; 12]%nat.
Lemma nt_rings_order : map Z.of_nat nt_rings = firstn 8 (skipn 2 OW.upd_order).
Proof. reflexivity. Qed.

(* over a list variable: with `calm' in the term the Qed conversion unfolds it and does not end *)
Definition runs_g (lv : list ident) (ge : genv) (pool : block) (m : mem) (L : nat) (k : Z) : Prop :=
  exists id b o, In id lv /\ ObjCensus.list_of id = Z.of_nat L /\ Genv.find_symbol ge id = Some b
    /\ Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o).
Definition lists_g (lv : list ident) (ge : genv) (m : mem) : Prop :=
  exists pool la gmo rs, Genv.find_symbol ge OLP._gObjectPool = Some pool /\ Genv.find_symbol ge OLP._gObjectListArray = Some la
    /\ Genv.find_symbol ge OLP._gMarioObject = Some gmo /\ OW.rings m pool la = Some rs
    /\ (exists k, nth 0 rs [] = [k] /\ Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k))
    /\ forall L k, In L nt_rings -> In k (nth L rs []) -> runs_g lv ge pool m L k.
Definition runs_in : genv -> block -> mem -> nat -> Z -> Prop := runs_g calm.
Definition lists_ok : genv -> mem -> Prop := lists_g calm.

(* ---- 1. the check ---- *)
Definition of_ring (lv : list ident) (L : nat) : list ident := filter (fun id => ObjCensus.list_of id =? Z.of_nat L) lv.
Definition tab_of (lv : list ident) : list (nat * list ident) := map (fun L => (L, of_ring lv L)) nt_rings.
Definition nt_tab : list (nat * list ident) := tab_of calm.
Definition lists_t (tab : list (nat * list ident)) (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge OLP._gObjectPool, Genv.find_symbol ge OLP._gObjectListArray, Genv.find_symbol ge OLP._gMarioObject with
  | Some pool, Some la, Some gmo =>
      match OW.rings m pool la with
      | Some rs =>
          match nth 0 rs [], CM.load Mint32 m gmo 0 with [k], Some v => OW.veqb v (OW.slot_v pool k) | _, _ => false end
          && forallb (fun p => forallb (fun k => existsb (OW.runs ge pool m k) (snd p)) (nth (fst p) rs [])) tab
      | None => false end
  | _, _, _ => false end.
Definition lists_b (ge : genv) (m : mem) : bool := lists_t nt_tab ge m.

Lemma runs_load : forall ge pool m k id, OW.runs ge pool m k id = true ->
  exists b o, Genv.find_symbol ge id = Some b /\ Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o).
Proof.
  intros ge pool m k id H. unfold OW.runs, OW.ld32 in H. rewrite CM.load_eq in H.
  destruct (Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b o]|]; try discriminate H.
  unfold OW.sym_is in H. destruct (Genv.find_symbol ge id) as [b'|]; [ | discriminate H ].
  apply Pos.eqb_eq in H. subst b'. exists b, o. split; reflexivity.
Qed.
Lemma of_ring_in : forall lv L id, In id (of_ring lv L) -> In id lv /\ ObjCensus.list_of id = Z.of_nat L.
Proof. intros lv L id H. unfold of_ring in H. apply filter_In in H as (A & B). apply Z.eqb_eq in B. exact (conj A B). Qed.
Lemma lists_t_ok : forall lv ge m, lists_t (tab_of lv) ge m = true -> lists_g lv ge m.
Proof.
  intros lv ge m H. unfold lists_t in H. unfold lists_g.
  destruct (Genv.find_symbol ge OLP._gObjectPool) as [pool|]; [ | discriminate H ].
  destruct (Genv.find_symbol ge OLP._gObjectListArray) as [la|]; [ | discriminate H ].
  destruct (Genv.find_symbol ge OLP._gMarioObject) as [gmo|]; [ | discriminate H ].
  destruct (OW.rings m pool la) as [rs|] eqn:R; [ | discriminate H ]. apply andb_prop in H as (H0 & H1).
  exists pool, la, gmo, rs. do 4 (split; [ first [ reflexivity | exact R ] | ]). split.
  - destruct (nth 0 rs []) as [| k [| ? ?]]; try discriminate H0. rewrite CM.load_eq in H0.
    destruct (Mem.load Mint32 m gmo 0) as [v|]; [ | discriminate H0 ]. unfold OW.veqb in H0.
    destruct (Val.eq v (OW.slot_v pool k)) as [->|]; [ | discriminate H0 ]. exists k. split; reflexivity.
  - intros L k HL Hk. rewrite forallb_forall in H1. specialize (H1 (L, of_ring lv L) (in_map (fun L => (L, of_ring lv L)) _ _ HL)).
    cbn [fst snd] in H1. rewrite forallb_forall in H1. specialize (H1 k Hk). apply existsb_exists in H1 as (id & Hid & Hr).
    destruct (of_ring_in _ _ _ Hid) as (A & B). destruct (runs_load _ _ _ _ _ Hr) as (b & o & S & Ld).
    exists id, b, o. exact (conj A (conj B (conj S Ld))).
Qed.
Theorem lists_b_ok : forall ge m, lists_b ge m = true -> lists_ok ge m.
Proof. exact (lists_t_ok calm). Qed.

(* ---- 2. what each ring can hold ---- *)
Lemma nt_tab_value : of_ring calm 0 = [behavior_data._bhvMario] /\ of_ring calm 2 = [] /\ of_ring calm 5 = []
  /\ of_ring calm 4 = [behavior_data._bhvBobombBuddyOpensCannon] /\ of_ring calm 10 = [behavior_data._bhvPoleGrabbing].
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma of_ring_mk : forall lv L id, In id lv -> ObjCensus.list_of id = Z.of_nat L -> In id (of_ring lv L).
Proof. intros lv L id A B. unfold of_ring. apply filter_In. split; [ exact A | apply Z.eqb_eq; exact B ]. Qed.

(* ---- 3. the script VM keeps the list ---- *)
Definition vm_chk (tab : list BhvVM.vst) (lv : list ident) : bool :=
  forallb (fun st => negb (mem_i (BhvVM.v_s st) lv)
    || match BhvVM.succs st with
       | Some l => forallb (fun x => Pos.eqb (BhvVM.v_s x) (BhvVM.v_s st)
                                     || (mem_i (BhvVM.v_s x) lv && (ObjCensus.list_of (BhvVM.v_s x) =? ObjCensus.list_of (BhvVM.v_s st)))) l
       | None => true end) tab.
Lemma vm_chk_ok : vm_chk BhvVM.vm_tab calm = true.
Proof. vm_compute. reflexivity. Qed.
Lemma vm_chk_step : forall tab lv, vm_chk tab lv = true -> forall st l st', In st tab -> In (BhvVM.v_s st) lv ->
  BhvVM.succs st = Some l -> In st' l -> In (BhvVM.v_s st') lv /\ ObjCensus.list_of (BhvVM.v_s st') = ObjCensus.list_of (BhvVM.v_s st).
Proof.
  intros tab lv H st l st' I Hl S I'. unfold vm_chk in H. rewrite forallb_forall in H. specialize (H st I). cbv beta in H.
  apply mem_i_in in Hl. rewrite Hl, S in H. cbn [negb orb] in H. rewrite forallb_forall in H. specialize (H st' I'). cbv beta in H.
  apply orb_prop in H as [H | H].
  - apply Pos.eqb_eq in H. rewrite H. split; [ apply mem_i_in; exact Hl | reflexivity ].
  - apply andb_prop in H as (A & B). apply mem_i_in in A. apply Z.eqb_eq in B. exact (conj A B).
Qed.
Theorem vm_list : forall st l st', In st BhvVM.vm_tab -> In (BhvVM.v_s st) calm -> BhvVM.succs st = Some l -> In st' l ->
  In (BhvVM.v_s st') calm /\ ObjCensus.list_of (BhvVM.v_s st') = ObjCensus.list_of (BhvVM.v_s st).
Proof. exact (vm_chk_step _ _ vm_chk_ok). Qed.
(* as a family (ObjFamily.Qfam's shape) *)
Definition Qlist (s0 : ident) (st : BhvVM.vst) : Prop := In (BhvVM.v_s st) calm /\ ObjCensus.list_of (BhvVM.v_s st) = ObjCensus.list_of s0.
Theorem Qlist_closed : forall s0 st l st', In st BhvVM.vm_tab -> Qlist s0 st -> BhvVM.succs st = Some l -> In st' l -> Qlist s0 st'.
Proof. intros s0 st l st' I (A & B) S I'. destruct (vm_list st l st' I A S I') as (A' & B'). split; [ exact A' | rewrite B'; exact B ]. Qed.

(* ---- 4. a step that leaves the rings, gMarioObject and the script words ---- *)
Lemma lists_g_same : forall lv (ge : genv) m m',
  (forall pool la, Genv.find_symbol ge OLP._gObjectPool = Some pool -> Genv.find_symbol ge OLP._gObjectListArray = Some la ->
     OW.rings m' pool la = OW.rings m pool la) ->
  (forall gmo, Genv.find_symbol ge OLP._gMarioObject = Some gmo -> Mem.load Mint32 m' gmo 0 = Mem.load Mint32 m gmo 0) ->
  (forall pool k, Genv.find_symbol ge OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT ->
     Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_CMD) = Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD)) ->
  lists_g lv ge m -> lists_g lv ge m'.
Proof.
  intros lv ge m m' KR KM KC (pool & la & gmo & rs & S1 & S2 & S3 & R & (k0 & E0 & L0) & W). exists pool, la, gmo, rs.
  do 3 (split; [ assumption | ]). split; [ rewrite (KR pool la S1 S2); exact R | split ].
  - exists k0. split; [ exact E0 | rewrite (KM gmo S3); exact L0 ].
  - intros L k HL Hk. destruct (W L k HL Hk) as (id & b & o & A & B & C & D). exists id, b, o.
    assert (Hr : 0 <= k < OW.NSLOT).
    { refine (ObjLoop.ring_k _ _ _ _ _ _ R _ Hk). unfold nt_rings in HL. cbn [In] in HL. unfold OW.NLIST. lia. }
    rewrite (KC pool k S1 Hr). exact (conj A (conj B (conj C D))).
Qed.
