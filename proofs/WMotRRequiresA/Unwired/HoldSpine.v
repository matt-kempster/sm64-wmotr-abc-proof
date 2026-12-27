(* ======================================================================= *)
(* HoldSpine.v -- the spine's own facts at the cuts of update_objects,      *)
(* piece by piece (HoldFrame.Hspine): each real callee's row, and the       *)
(* body's own stores.  The two list walks (pieces 11 and 16) are not here:  *)
(* the joint induction with clause H gives them (HoldAll.sp_ter, sp_nt).    *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Cop Clight ClightBigstep Memory Maps Globalenvs Events.
From SM64.Generated Require object_list_processor.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve NoAImpliesNoFlyLinked.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop ClearKeep FrameCalls ObjStores.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame.
Import ListNotations.
Local Open Scope Z_scope.
Module HF := HoldFrame.
Module FC := FrameCalls.

Definition clocks : list ident := [OLP._get_current_clock; OLP._get_clock_difference].
(* a piece of plain stores and clock calls *)
Definition plain (s : statement) : bool :=
  match OP.clE s with
  | Some l => forallb (fun o => match o with FC.OCall _ => false | FC.OAny f _ _ => existsb (Pos.eqb f) clocks | FC.OBlk s0 => ObjStores.sok s0 end) l
  | None => false end.
Definition blks : list nat := [0; 1; 2; 3; 4; 7; 8; 10; 13; 15; 17; 19; 21; 22; 24; 25; 26]%nat.
Lemma blks_ok : forallb (fun j => plain (nth j HF.cps Sskip)) blks = true.
Proof. vm_compute. reflexivity. Qed.
Lemma clocks_uo : forallb (fun f => existsb (Pos.eqb f) OP.uo_callees) clocks = true.
Proof. vm_compute. reflexivity. Qed.
Lemma win_10 : nth 10 HF.cps Sskip = OP.uo_win.
Proof. vm_compute. reflexivity. Qed.

Section SPINE.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation PF f := (@ClearKeep.Pobjc lp bm bc oc0 SafeB f).
Notation A := (PF ClearKeep.pf_on).
Notation An := (PF ClearKeep.pf_off).
Notation AA := (HF.AA lp bm bc oc0 SafeB).
Notation fblk := (HF.fblk lp SafeB).

(* the rows, all PROVED in HeightFrame (Hst: ObjStores.stores_safe's shape) *)
Hypothesis Hclock : forall Q, OP.call_keeps G Q OLP._get_current_clock /\ OP.call_keeps G Q OLP._get_clock_difference.
Hypothesis Hst : forall f b s, ObjStores.sok s = true -> fblk b ->
  OP.safeE G (fun m => PF f m /\ OP.noref G b m) (OP.uo_env b) s.
Hypothesis Hdebug : OP.call_keeps G A OLP._reset_debug_objectinfo /\ OP.call_keeps G A OLP._stub_debug_5
  /\ OP.call_keeps G A OLP._try_print_debug_mario_object_info.
Hypothesis Hclear : OP.call_rel G A (fun m => A m /\ OW.post_clear G m) OLP._clear_dynamic_surfaces.
Hypothesis Hplat : OP.call_keeps G A OLP._apply_mario_platform_displacement.
Hypothesis Hcoll : OP.call_keeps G An OLP._detect_object_collisions.
Hypothesis Hunl : OP.call_keeps G An OLP._unload_deactivated_objects.
Hypothesis Hmplat : OP.call_rel G An A OLP._update_mario_platform.

Lemma env_no : forall b f, In f OP.uo_callees -> (OP.uo_env b) ! f = None.
Proof.
  intros b f Hin. unfold OP.uo_env. rewrite PTree.gso; [ apply PTree.gempty | ]. intros ->.
  pose proof (proj1 (forallb_forall _ _) OP.uo_env_callees _ Hin) as N. cbv beta in N. rewrite Pos.eqb_refl in N. discriminate N.
Qed.

Lemma blk : forall f b j, fblk b -> In j blks ->
  OP.srel G (OP.uo_env b) (fun m => PF f m /\ OP.nrv G b m) (fun m => PF f m /\ OP.nrv G b m) (nth j HF.cps Sskip).
Proof.
  intros f b j Fb Hj. pose proof (proj1 (forallb_forall _ _) blks_ok j Hj) as C. cbv beta in C. unfold plain in C.
  destruct (OP.clE (nth j HF.cps Sskip)) as [l |] eqn:El; [ | discriminate C ].
  refine (OP.clE_sound G _ (OP.uo_env b) _ l El _). rewrite Forall_forall. intros o Ho.
  pose proof (proj1 (forallb_forall _ _) C o Ho) as K. destruct o as [g | g fty al | s]; [ discriminate K | | ].
  - apply OP.existsb_in in K.
    assert (Kg : OP.call_keeps G (PF f) g) by (destruct (Hclock (PF f)) as (K1 & K2); destruct K as [<- | [<- | []]]; [ exact K1 | exact K2 ]).
    assert (Ug : In g OP.uo_callees) by exact (OP.existsb_in _ _ (proj1 (forallb_forall _ _) clocks_uo g K)).
    split; [ exact (env_no b g Ug) | exact (OP.call_keeps_and _ _ _ _ Kg (OP.noref_uo lp H12 b g Ug)) ].
  - intros le m t le' m' out (Hp & Hv & Hn) X.
    destruct (Hst f b s K Fb _ _ _ _ _ _ (conj Hp Hn) X) as (Hp' & Hn').
    exact (conj Hp' (conj (proj1 (OP.exec_valid G) _ _ _ _ _ _ _ _ X b Hv) Hn')).
Qed.

Lemma call_at : forall b j n f P Q, nth_error [5; 6; 9; 11; 12; 14; 16; 18; 20; 23]%nat n = Some j ->
  nth_error [OLP._reset_debug_objectinfo; OLP._stub_debug_5; OLP._clear_dynamic_surfaces; OLP._update_terrain_objects;
    OLP._apply_mario_platform_displacement; OLP._detect_object_collisions; OLP._update_non_terrain_objects;
    OLP._unload_deactivated_objects; OLP._update_mario_platform; OLP._try_print_debug_mario_object_info] n = Some f ->
  existsb (Pos.eqb f) OP.uo_callees = true -> OP.call_rel G P Q f ->
  OP.srel G (OP.uo_env b) (fun m => P m /\ OP.nrv G b m) (fun m => Q m /\ OP.nrv G b m) (nth j HF.cps Sskip).
Proof.
  intros b j n f P Q Ej Ef U R. rewrite (HF.cnth n j f Ej Ef). apply OP.existsb_in in U.
  apply OP.srel_call; [ reflexivity | exact (env_no b f U) | ].
  intros bf fd m vargs t m' vr S F (Hx & Hn) E.
  exact (conj (R bf fd m vargs t m' vr S F Hx E) (OP.noref_uo lp H12 b f U bf fd m vargs t m' vr S F Hn E)).
Qed.

Theorem spine : forall b j, fblk b -> (j < 27)%nat -> j <> 11%nat -> j <> 16%nat ->
  OP.srel G (OP.uo_env b) (fun m => AA (HF.fro j) m /\ OP.nrv G b m) (fun m => AA (nth j HF.ends Se) m /\ OP.nrv G b m) (nth j HF.cps Sskip).
Proof.
  intros b j Fb Hj N11 N16. destruct Hdebug as (D1 & D2 & D3).
  pose proof (fun f i => blk f b i Fb) as B.
  do 27 (try (destruct j as [| j]; [ first
    [ exact (False_ind _ (N11 eq_refl)) | exact (False_ind _ (N16 eq_refl))
    | refine (B ClearKeep.pf_on _ _); cbn [In blks]; clear; tauto | refine (B ClearKeep.pf_off _ _); cbn [In blks]; clear; tauto
    | exact (call_at b _ 0 _ _ _ eq_refl eq_refl ltac:(vm_compute; reflexivity) D1)
    | exact (call_at b _ 1 _ _ _ eq_refl eq_refl ltac:(vm_compute; reflexivity) D2)
    | exact (call_at b _ 2 _ _ _ eq_refl eq_refl ltac:(vm_compute; reflexivity) Hclear)
    | exact (call_at b _ 5 _ _ _ eq_refl eq_refl ltac:(vm_compute; reflexivity) Hcoll)
    | exact (call_at b _ 7 _ _ _ eq_refl eq_refl ltac:(vm_compute; reflexivity) Hunl)
    | exact (call_at b _ 8 _ _ _ eq_refl eq_refl ltac:(vm_compute; reflexivity) Hmplat)
    | exact (call_at b _ 9 _ _ _ eq_refl eq_refl ltac:(vm_compute; reflexivity) D3)
    | idtac ] | ])); [ | | exfalso; lia ].
  - (* 10: the window after the clear also keeps post_clear *)
    intros le m t le' m' out ((Ha & Hr) & Hn) X.
    destruct (B ClearKeep.pf_on 10%nat ltac:(cbn [In blks]; tauto) _ _ _ _ _ _ (conj Ha Hn) X) as (Ha' & Hn').
    refine (conj (conj Ha' _) Hn'). rewrite win_10 in X.
    refine (OP.clE_sound G (OW.post_clear G) (OP.uo_env b) OP.uo_win _ OP.win_cl _ _ _ _ _ _ _ Hr X).
    constructor; [ split; [ exact (env_no b _ ltac:(rewrite OP.uo_callees_eq; cbn; tauto)) | exact (proj2 (Hclock _)) ] | ].
    constructor; [ | constructor ].
    exact (OP.cc2_store G b _ (fun ch m1 ofs v m1' R1 S1 => OW.post_clear_store G ch m1 b ofs v m1' (proj1 Fb) R1 S1)).
  - (* 12: A goes in, An comes out *)
    intros le m t le' m' out H X.
    destruct (call_at b 12 4 _ _ _ eq_refl eq_refl ltac:(vm_compute; reflexivity) Hplat le m t le' m' out H X) as ((P1 & P2 & P3 & _ & P4) & Hn).
    exact (conj (conj P1 (conj P2 (conj P3 (conj I P4)))) Hn).
Qed.
End SPINE.
