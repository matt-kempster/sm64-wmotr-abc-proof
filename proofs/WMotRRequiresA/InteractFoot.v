(* ======================================================================= *)
(* InteractFoot (GOAL 2, C4(ii), 2026-11-29): Mario's interaction          *)
(* footprint, from the generated mario_process_interactions.               *)
(*                                                                         *)
(* THE LEMMA (mpi_foot): run the real mario_process_interactions on        *)
(* Mario's state from a memory m0 of the WMotR frame.  Then the memory it  *)
(* returns differs from m0 only in                                         *)
(*   - Mario's state block, outside heldObj / riddenObj / marioObj;        *)
(*   - Mario's object slot and the slots of his collided objects (the     *)
(*     first numCollidedObjs entries of his collidedObjs), outside the     *)
(*     protected cells: in every slot the script cells (curBhvCommand     *)
(*     460, behavior 524); in Mario's slot the collision cells [112,136); *)
(*     in a collided slot oInteractType [304, 308);                       *)
(*   - global blocks other than mpi_kept (the object pool, Mario's state, *)
(*     the handler table, the course and level numbers, the object        *)
(*     lists and free list, gMarioObject, gObjectCounter);                *)
(*   - blocks allocated during the call;                                  *)
(* and Mario's action is the one he had or one of mpi_acts (all in        *)
(* R_noA, mpi_acts_noA).  Corollaries: a slot neither Mario's nor         *)
(* collided is unchanged byte for byte (mpi_other_slot: no INTERACTED bit *)
(* lands there); no slot changes its script cells (mpi_script: nothing is *)
(* spawned); mpi_kept_glob; mpi_action (no star-dance / ending action).   *)
(*                                                                         *)
(* THE DISPATCH (proved here, not assumed): the loop calls the handler it  *)
(* loads from the writable sInteractionHandlers table.  The table is       *)
(* pinned to its boot value (Hitab, the MWFReal R9 form), and the object  *)
(* a handler gets is mario_get_collided_object's: a collided slot whose   *)
(* oInteractType EQUALS the table entry's type (walked below, mgco_ok).   *)
(* A collided object's type is a WMotR type (Htypes), so the handler is   *)
(* one of the six of live_h (computed off the generated initializer):     *)
(* interact_coin, _cannon_base, _pole, _breakable, _cap, _text.           *)
(* interact_star_or_key is never called.  mgco never returns NULL here:   *)
(* the bit of m->collidedObjInteractTypes the loop tests names a collided *)
(* object of that type (Hcit); the loop only clears bits (cit_ok).        *)
(*                                                                         *)
(* PROVED handler: interact_coin keeps the contract (coin_hcon): it      *)
(* stores m->numCoins, m->healCounter and the coin's oInteractStatus, and *)
(* its 100-coin star branch is dead because the course is 23 (Hlvl, the   *)
(* frame invariant's pin; course_val).                                     *)
(*                                                                         *)
(* WHAT IS STILL A HYPOTHESIS (named, Section IF, premises of mpi_foot):  *)
(*   - five handler contracts hcon (Hc_cannon, Hc_pole, Hc_breakable,     *)
(*     Hc_cap, Hc_text): keep Inv and m's collided-types word; and Hckpw  *)
(*     for check_kick_or_punch_wall;                                       *)
(*   - the world at the call: Hmo, Hcl, Hncoll, Htypes, Hitab, Hc0, Hcit, *)
(*     Hlvl.                                                               *)
(* The NaSplit row for mario_process_interactions is NOT discharged: the   *)
(* row asks the whole frame world, this file proves a footprint.           *)
(* Consumer: the objects invariant's open bhvMario@9 obligation (C3/C4).   *)
(* ======================================================================= *)

From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require interaction mario level_update object_list_processor.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve MWFReal.
From SM64.Proofs Require Import WMotRWorld NoAActions.
From SM64.Proofs.WMotRRequiresA Require Import RenderAnim.
From SM64.Proofs.WMotRRequiresA Require CollWalk FfWorld ObjLoop ObjPhase.
From SM64.Proofs Require RealFrameValue.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module INT := interaction.
Module OLP := object_list_processor.
Module LU := level_update.

Ltac le_simp :=
  repeat first [ rewrite PTree.gss
               | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity) ].

Definition SLOT : Z := 608.
Definition NSL : Z := 240.

(* ---------------------------------------------------------------------- *)
(* 1. The table, computed.                                                *)
(* ---------------------------------------------------------------------- *)

(* the six handlers of WMotR's interact types (WMotRWorld.wmotr_interact_types
   minus 0) *)
Definition live_h : list (Z * ident) :=
  [(16, INT._interact_coin); (16384, INT._interact_cannon_base); (64, INT._interact_pole);
   (512, INT._interact_breakable); (32, INT._interact_cap); (8388608, INT._interact_text)].

(* cell k a type and cell k+1 a handler: a WMotR type goes with a live handler,
   at offset 0 *)
Definition pair_ok (k : nat) : bool :=
  match nth_error itab_init k, nth_error itab_init (S k) with
  | Some (Init_int32 t), Some (Init_addrof h o) =>
      negb (existsb (Z.eqb (Int.unsigned t)) wmotr_interact_types)
      || (existsb (fun p => Z.eqb (fst p) (Int.unsigned t) && Pos.eqb (snd p) h) live_h
          && Ptrofs.eq o Ptrofs.zero)
  | _, _ => true
  end.

Lemma pairs_ok : forallb pair_ok (seq 0 62) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma pair_live : forall k t h o,
  nth_error itab_init k = Some (Init_int32 t) ->
  nth_error itab_init (S k) = Some (Init_addrof h o) ->
  In (Int.unsigned t) wmotr_interact_types ->
  In (Int.unsigned t, h) live_h /\ o = Ptrofs.zero.
Proof.
  intros k t h o E1 E2 Hin.
  assert (Hk : (k < 62)%nat).
  { assert (L : (S k < length itab_init)%nat) by (apply nth_error_Some; congruence).
    rewrite itab_len in L. lia. }
  pose proof pairs_ok as P. rewrite forallb_forall in P.
  specialize (P k ltac:(apply in_seq; lia)). unfold pair_ok in P. rewrite E1, E2 in P.
  assert (T : existsb (Z.eqb (Int.unsigned t)) wmotr_interact_types = true).
  { apply existsb_exists. exists (Int.unsigned t). split; [ exact Hin | apply Z.eqb_refl ]. }
  rewrite T in P. cbn [negb orb] in P. apply andb_prop in P as [P1 P2].
  apply existsb_exists in P1 as ([t' h'] & Hp & Eq). cbn [fst snd] in Eq.
  apply andb_prop in Eq as [Et Eh]. apply Z.eqb_eq in Et. apply Pos.eqb_eq in Eh. subst t' h'.
  split; [ exact Hp | ].
  generalize (Ptrofs.eq_spec o Ptrofs.zero). rewrite P2. auto.
Qed.

(* the actions the live handlers and check_kick_or_punch_wall can set:
   ACT_READING_SIGN, ACT_WAITING_FOR_DIALOG, ACT_PUTTING_ON_CAP, ACT_IN_CANNON,
   ACT_GRAB_POLE_SLOW, ACT_GRAB_POLE_FAST, ACT_MOVE_PUNCHING *)
Definition mpi_acts : list Z := [4872; 4874; 4925; 4977; 1049409; 1049410; 8389719].

Lemma mpi_acts_noA : forall a, In a mpi_acts -> In a R_noA_list.
Proof.
  intros a H. unfold mpi_acts in H.
  repeat (destruct H as [<- | H]; [ unfold R_noA_list; cbn [In]; tauto | ]). destruct H.
Qed.

(* the globals the call keeps byte for byte *)
Definition mpi_kept : list ident :=
  [LU._gMarioStates; OLP._gObjectPool; INT._sInteractionHandlers; LU._gCurrCourseNum;
   mario._gCurrLevelNum; OLP._gFreeObjectList; OLP._gObjectListArray; OLP._gObjectLists;
   OLP._gObjectCounter; OLP._gMarioObject].

(* ---------------------------------------------------------------------- *)
(* 2. The footprint.                                                      *)
(* ---------------------------------------------------------------------- *)

(* the table's shape: cell 2j a type, cell 2j+1 a handler *)
Definition shape_ok (j : nat) : bool :=
  match nth_error itab_init (2 * j), nth_error itab_init (S (2 * j)) with
  | Some (Init_int32 _), Some (Init_addrof _ _) => true
  | _, _ => false
  end.

Lemma shapes_ok : forallb shape_ok (seq 0 31) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma tab_shape : forall j, (j < 31)%nat ->
  exists t h o, nth_error itab_init (2 * j) = Some (Init_int32 t)
    /\ nth_error itab_init (S (2 * j)) = Some (Init_addrof h o).
Proof.
  intros j Hj. pose proof shapes_ok as P. rewrite forallb_forall in P.
  specialize (P j ltac:(apply in_seq; lia)). unfold shape_ok in P.
  destruct (nth_error itab_init (2 * j)) as [[] | ]; try discriminate P.
  destruct (nth_error itab_init (S (2 * j))) as [[] | ]; try discriminate P.
  eauto.
Qed.

(* bits *)
Lemma sub_bits : forall c c0 t, Int.and c (Int.not c0) = Int.zero ->
  Int.and c t <> Int.zero -> Int.and c0 t <> Int.zero.
Proof.
  intros c c0 t H N E. apply N. apply Int.same_bits_eq. intros i Hi.
  pose proof (f_equal (fun x => Int.testbit x i) H) as A.
  pose proof (f_equal (fun x => Int.testbit x i) E) as B. cbv beta in A, B.
  rewrite Int.bits_and in A, B |- * by exact Hi. rewrite Int.bits_not in A by exact Hi.
  rewrite Int.bits_zero in A, B |- *.
  destruct (Int.testbit c i), (Int.testbit c0 i), (Int.testbit t i); cbn in *; congruence.
Qed.

Lemma sub_clear : forall c c0 t, Int.and c (Int.not c0) = Int.zero ->
  Int.and (Int.and c (Int.not t)) (Int.not c0) = Int.zero.
Proof.
  intros c c0 t H. apply Int.same_bits_eq. intros i Hi.
  pose proof (f_equal (fun x => Int.testbit x i) H) as A. cbv beta in A.
  repeat (rewrite Int.bits_and in A by exact Hi). repeat (rewrite Int.bits_not in A by exact Hi).
  repeat (rewrite Int.bits_and by exact Hi). repeat (rewrite Int.bits_not by exact Hi).
  rewrite Int.bits_zero in A |- *.
  destruct (Int.testbit c i), (Int.testbit c0 i), (Int.testbit t i); cbn in *; congruence.
Qed.

Lemma dm_mgco : (prog_defmap INT.prog) ! INT._mario_get_collided_object
  = Some (Gfun (Internal INT.f_mario_get_collided_object)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_coin : (prog_defmap INT.prog) ! INT._interact_coin = Some (Gfun (Internal INT.f_interact_coin)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cannon : (prog_defmap INT.prog) ! INT._interact_cannon_base
  = Some (Gfun (Internal INT.f_interact_cannon_base)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_pole : (prog_defmap INT.prog) ! INT._interact_pole = Some (Gfun (Internal INT.f_interact_pole)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_breakable : (prog_defmap INT.prog) ! INT._interact_breakable
  = Some (Gfun (Internal INT.f_interact_breakable)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cap : (prog_defmap INT.prog) ! INT._interact_cap = Some (Gfun (Internal INT.f_interact_cap)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_text : (prog_defmap INT.prog) ! INT._interact_text = Some (Gfun (Internal INT.f_interact_text)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ckpw : (prog_defmap INT.prog) ! INT._check_kick_or_punch_wall
  = Some (Gfun (Internal INT.f_check_kick_or_punch_wall)).
Proof. vm_compute. reflexivity. Qed.


Section IF.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Variables bm pb : block.
  Variable km : Z.
  Variable m0 : mem.

  (* the world at the call: Mario's state is gMarioStates, his object is
     slot km of gObjectPool, his collided list holds NULL or other slots,
     the collided objects have WMotR types, the table holds its boot value *)
  Hypothesis Hbm : Genv.find_symbol ge LU._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge OLP._gObjectPool = Some pb.
  Hypothesis Hkm : 0 <= km < NSL.
  Hypothesis Hnb : Ple (Genv.genv_next ge) (Mem.nextblock m0).
  Hypothesis Hmo : Mem.load Mint32 m0 bm 136 = Some (Vptr pb (Ptrofs.repr (km * SLOT))).
  Hypothesis Hcl : forall i v, 0 <= i < 4 ->
    Mem.load Mint32 m0 pb (km * SLOT + 120 + 4 * i) = Some v ->
    v = Vint Int.zero \/ exists k, 0 <= k < NSL /\ k <> km /\ v = Vptr pb (Ptrofs.repr (k * SLOT)).

  (* slot k is in Mario's collided list (one of the first numCollidedObjs) *)
  Definition coll_at (k : Z) : Prop :=
    0 <= k < NSL /\ exists n i, Mem.load Mint16signed m0 pb (km * SLOT + 118) = Some (Vint n)
      /\ 0 <= i < Int.signed n /\ i < 4
      /\ Mem.load Mint32 m0 pb (km * SLOT + 120 + 4 * i) = Some (Vptr pb (Ptrofs.repr (k * SLOT))).

  Hypothesis Htypes : forall k, coll_at k ->
    exists t, Mem.load Mint32 m0 pb (k * SLOT + 304) = Some (Vint t)
      /\ In (Int.unsigned t) wmotr_interact_types.
  Hypothesis Hitab : forall tb ofs v,
    Genv.find_symbol ge INT._sInteractionHandlers = Some tb ->
    Mem.load Mint32 m0 tb ofs = Some v -> itab_val ge ofs v.

  Definition bm_prot (ofs : Z) : Prop := (124 <= ofs < 128) \/ (132 <= ofs < 140).
  Definition slot_prot (k d : Z) : Prop :=
    (k = km /\ 112 <= d < 136)
    \/ (coll_at k /\ 304 <= d < 308)
    \/ (460 <= d < 464) \/ (524 <= d < 528).
  Definition act_slot (k : Z) : Prop := k = km \/ coll_at k.

  Definition FP (b : block) (ofs : Z) : Prop :=
    (b = bm /\ ~ bm_prot ofs)
    \/ (b = pb /\ exists k, act_slot k /\ k * SLOT <= ofs < k * SLOT + SLOT
                         /\ ~ slot_prot k (ofs - k * SLOT))
    \/ (exists id, Genv.find_symbol ge id = Some b /\ ~ In id mpi_kept)
    \/ ~ Plt b (Mem.nextblock m0).

  Definition act_ok (m : mem) : Prop :=
    forall a, Mem.load Mint32 m bm 12 = Some (Vint a) ->
      Mem.load Mint32 m0 bm 12 = Some (Vint a) \/ In (Int.unsigned a) mpi_acts.

  Definition Inv (m : mem) : Prop :=
    Mem.unchanged_on (fun b ofs => ~ FP b ofs) m0 m /\ act_ok m.

  Lemma Inv_refl : Inv m0.
  Proof. split; [ apply Mem.unchanged_on_refl | intros a H; left; exact H ]. Qed.

  (* ---- symbols ---- *)
  Lemma sym_valid : forall id b, Genv.find_symbol ge id = Some b -> Plt b (Mem.nextblock m0).
  Proof.
    intros id b H. eapply Plt_Ple_trans; [ exact (Genv.genv_symb_range _ _ H) | exact Hnb ].
  Qed.

  Lemma sym_inj : forall i1 i2 b, Genv.find_symbol ge i1 = Some b ->
    Genv.find_symbol ge i2 = Some b -> i1 = i2.
  Proof. intros i1 i2 b H1 H2. eapply Genv.genv_vars_inj; eassumption. Qed.

  Lemma sym_ne : forall i1 i2 b1 b2, Genv.find_symbol ge i1 = Some b1 ->
    Genv.find_symbol ge i2 = Some b2 -> i1 <> i2 -> b1 <> b2.
  Proof. intros i1 i2 b1 b2 H1 H2 N E. subst b2. exact (N (sym_inj _ _ _ H1 H2)). Qed.

  Lemma bm_pb : bm <> pb.
  Proof. exact (sym_ne _ _ _ _ Hbm Hpb ltac:(vm_compute; discriminate)). Qed.

  Lemma kept_in : forall id b, In id mpi_kept -> Genv.find_symbol ge id = Some b ->
    forall id', Genv.find_symbol ge id' = Some b -> In id' mpi_kept.
  Proof. intros id b Hin H id' H'. rewrite (sym_inj _ _ _ H' H). exact Hin. Qed.

  (* a slot window determines its slot *)
  Lemma win_uniq : forall k k' ofs, k * SLOT <= ofs < k * SLOT + SLOT ->
    k' * SLOT <= ofs < k' * SLOT + SLOT -> k = k'.
  Proof. intros k k' ofs H1 H2. unfold SLOT in *. nia. Qed.

  (* ---- the cells FP misses ---- *)
  Lemma nfp_kept : forall id b ofs, In id mpi_kept -> Genv.find_symbol ge id = Some b ->
    b <> bm -> b <> pb -> ~ FP b ofs.
  Proof.
    intros id b ofs Hin Hs N1 N2 [(E & _) | [(E & _) | [(id' & Hs' & Hn) | Hf]]].
    - exact (N1 E).
    - exact (N2 E).
    - exact (Hn (kept_in _ _ Hin Hs _ Hs')).
    - exact (Hf (sym_valid _ _ Hs)).
  Qed.

  Lemma nfp_bm : forall ofs, bm_prot ofs -> ~ FP bm ofs.
  Proof.
    intros ofs Hp [(_ & Hn) | [(E & _) | [(id' & Hs' & Hn) | Hf]]].
    - exact (Hn Hp).
    - exact (bm_pb E).
    - apply Hn. refine (kept_in _ _ _ Hbm _ Hs'). cbn [mpi_kept In]. tauto.
    - exact (Hf (sym_valid _ _ Hbm)).
  Qed.

  Lemma nfp_slot : forall k d, 0 <= d < SLOT -> slot_prot k d -> ~ FP pb (k * SLOT + d).
  Proof.
    intros k d Hd Hp [(E & _) | [(_ & k' & _ & Hw & Hn) | [(id' & Hs' & Hn) | Hf]]].
    - exact (bm_pb (eq_sym E)).
    - assert (k' = k) by (apply (win_uniq k' k (k * SLOT + d)); [ exact Hw | lia ]). subst k'.
      apply Hn. replace (k * SLOT + d - k * SLOT) with d by lia. exact Hp.
    - apply Hn. refine (kept_in _ _ _ Hpb _ Hs'). cbn [mpi_kept In]. tauto.
    - exact (Hf (sym_valid _ _ Hpb)).
  Qed.

  (* a slot neither Mario's nor collided: every byte is out of FP *)
  Lemma nfp_other : forall k d, 0 <= d < SLOT -> k <> km -> ~ coll_at k -> ~ FP pb (k * SLOT + d).
  Proof.
    intros k d Hd N1 N2 [(E & _) | [(_ & k' & Ha & Hw & _) | [(id' & Hs' & Hn) | Hf]]].
    - exact (bm_pb (eq_sym E)).
    - assert (k' = k) by (apply (win_uniq k' k (k * SLOT + d)); [ exact Hw | lia ]). subst k'.
      destruct Ha as [E | C]; [ exact (N1 E) | exact (N2 C) ].
    - apply Hn. refine (kept_in _ _ _ Hpb _ Hs'). cbn [mpi_kept In]. tauto.
    - exact (Hf (sym_valid _ _ Hpb)).
  Qed.

  (* ---- reading protected cells through Inv ---- *)
  Lemma inv_load : forall m ch b ofs v, Inv m -> Plt b (Mem.nextblock m0) ->
    (forall i, ofs <= i < ofs + size_chunk ch -> ~ FP b i) ->
    Mem.load ch m0 b ofs = Some v -> Mem.load ch m b ofs = Some v.
  Proof.
    intros m ch b ofs v (U & _) Hv Hn L.
    erewrite Mem.load_unchanged_on_1; [ exact L | exact U | exact Hv | exact Hn ].
  Qed.

  Lemma Inv_trans : forall m1 m2, Inv m1 ->
    Mem.unchanged_on (fun b ofs => ~ FP b ofs) m1 m2 -> act_ok m2 -> Inv m2.
  Proof.
    intros m1 m2 (U1 & _) U2 A. split; [ exact (Mem.unchanged_on_trans _ _ _ _ U1 U2) | exact A ].
  Qed.

  (* a store inside FP that misses the action cell keeps Inv *)
  Lemma inv_store : forall m ch b ofs v m', Inv m ->
    Mem.store ch m b ofs v = Some m' ->
    (forall i, ofs <= i < ofs + size_chunk ch -> FP b i) ->
    (b <> bm \/ ofs + size_chunk ch <= 12 \/ 16 <= ofs) -> Inv m'.
  Proof.
    intros m ch b ofs v m' (U & A) S Hfp Hact. split.
    - refine (Mem.unchanged_on_trans _ _ _ _ U _).
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi Hn. exact (Hn (Hfp i Hi)).
    - intros a L. apply A. rewrite <- L. symmetry.
      apply (Mem.load_store_other _ _ _ _ _ _ S).
      destruct Hact as [N | [N | N]]; [ left; congruence | right; cbn; lia | right; cbn; lia ].
  Qed.

  Lemma inv_load_back : forall m ch b ofs v, Inv m -> Plt b (Mem.nextblock m0) ->
    (forall i, ofs <= i < ofs + size_chunk ch -> ~ FP b i) ->
    Mem.load ch m b ofs = Some v -> Mem.load ch m0 b ofs = Some v.
  Proof.
    intros m ch b ofs v HI Hv Hn L.
    destruct (Mem.valid_access_load m0 ch b ofs) as (w & Lw).
    { pose proof (Mem.load_valid_access _ _ _ _ _ L) as (Hp & Ha). split; [ | exact Ha ].
      intros i Hi. apply (Mem.unchanged_on_perm _ _ _ (proj1 HI) b i Cur Readable (Hn i Hi) Hv). exact (Hp i Hi). }
    rewrite (inv_load m ch b ofs w HI Hv Hn Lw) in L. rewrite Lw. exact L.
  Qed.

  Lemma Plt_bm : Plt bm (Mem.nextblock m0).
  Proof. exact (sym_valid _ _ Hbm). Qed.
  Lemma Plt_pb : Plt pb (Mem.nextblock m0).
  Proof. exact (sym_valid _ _ Hpb). Qed.

  Lemma inv_mo : forall m, Inv m -> Mem.load Mint32 m bm 136 = Some (Vptr pb (Ptrofs.repr (km * SLOT))).
  Proof.
    intros m H. apply (inv_load m _ _ _ _ H Plt_bm); [ | exact Hmo ].
    intros i Hi. apply nfp_bm. cbn in Hi. unfold bm_prot. lia.
  Qed.

  Lemma inv_slot : forall m ch k d v, Inv m -> 0 <= d -> d + size_chunk ch <= SLOT ->
    (forall j, d <= j < d + size_chunk ch -> slot_prot k j) ->
    Mem.load ch m0 pb (k * SLOT + d) = Some v -> Mem.load ch m pb (k * SLOT + d) = Some v.
  Proof.
    intros m ch k d v H Hd Hs Hp L. apply (inv_load m _ _ _ _ H Plt_pb); [ | exact L ].
    intros i Hi. replace i with (k * SLOT + (i - k * SLOT)) by lia.
    apply nfp_slot; [ lia | apply Hp; lia ].
  Qed.

  (* ---- interaction.c's layout in the linked program ---- *)
  Lemma cenv_int : forall id co, (prog_comp_env INT.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Proof.
    intros id co H. pose proof (linked12_LO_int lp H12) as LO.
    Local Transparent Linker_program.
    unfold linkorder, Linker_program, linkorder_program in LO. destruct LO as [_ HCo].
    exact (HCo id co H).
  Qed.

  Ltac fot := apply (fo_ok_lift (prog_comp_env INT.prog)); [ vm_compute; reflexivity | exact cenv_int ].
  Definition FOK (S f : ident) (d : Z) : Prop :=
    forall co, (genv_cenv ge) ! S = Some co -> field_offset ge f (co_members co) = OK (d, Full).
  Lemma fo_mobj : FOK INT._MarioState INT._marioObj 136. Proof. unfold FOK; fot. Qed.
  Lemma fo_act : FOK INT._MarioState INT._action 12. Proof. unfold FOK; fot. Qed.
  Lemma fo_flags : FOK INT._MarioState INT._flags 4. Proof. unfold FOK; fot. Qed.
  Lemma fo_inv : FOK INT._MarioState INT._invincTimer 38. Proof. unfold FOK; fot. Qed.
  Lemma fo_cit : FOK INT._MarioState INT._collidedObjInteractTypes 164. Proof. unfold FOK; fot. Qed.
  Lemma fo_coins : FOK INT._MarioState INT._numCoins 168. Proof. unfold FOK; fot. Qed.
  Lemma fo_heal : FOK INT._MarioState INT._healCounter 179. Proof. unfold FOK; fot. Qed.
  Lemma fo_ncoll : FOK INT._Object INT._numCollidedObjs 118. Proof. unfold FOK; fot. Qed.
  Lemma fo_colls : FOK INT._Object INT._collidedObjs 120. Proof. unfold FOK; fot. Qed.
  Lemma fo_ocit : FOK INT._Object INT._collidedObjInteractTypes 112. Proof. unfold FOK; fot. Qed.
  Lemma fo_ity : FOK INT._InteractionHandler INT._interactType 0. Proof. unfold FOK; fot. Qed.
  Lemma fo_hnd : FOK INT._InteractionHandler INT._handler 4. Proof. unfold FOK; fot. Qed.
  Lemma sz_ih : sizeof ge (Tstruct INT._InteractionHandler noattr) = 8.
  Proof. apply (ObjLoop.sz_ok_lift (prog_comp_env INT.prog)); [ vm_compute; reflexivity | exact cenv_int ]. Qed.

  Lemma u_sl : forall k d, 0 <= k < NSL -> 0 <= d < SLOT ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (k * SLOT)) (Ptrofs.repr d)) = k * SLOT + d.
  Proof.
    intros k d Hk Hd. unfold SLOT, NSL in *. rewrite CollWalk.u2 by (rewrite ?CollWalk.maxu; lia). reflexivity.
  Qed.

  (* p->f, p a temp holding (b, o) *)
  Lemma ev_pf : forall m le x S f ty ch d b o v, FOK S f d -> access_mode ty = By_value ch ->
    le ! x = Some (Vptr b o) ->
    eval_expr ge empty_env le m (Efield (Ederef (Etempvar x (tptr (Tstruct S noattr))) (Tstruct S noattr)) f ty) v ->
    Mem.loadv ch m (Vptr b (Ptrofs.add o (Ptrofs.repr d))) = Some v.
  Proof.
    intros m le x S f ty ch d b o v Hf Ha Hx H.
    destruct (ev_fld ge empty_env m le x S f ty v ch d Hf Ha H) as (b' & o' & Hx' & L).
    rewrite Hx in Hx'. injection Hx' as <- <-. exact L.
  Qed.

  (* m->f, m = (bm, 0) *)
  Lemma ev_mf : forall m le x f ty ch d v, FOK INT._MarioState f d -> access_mode ty = By_value ch ->
    0 <= d < 1024 -> le ! x = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge empty_env le m (Efield (Ederef (Etempvar x (tptr (Tstruct INT._MarioState noattr)))
                                          (Tstruct INT._MarioState noattr)) f ty) v ->
    Mem.load ch m bm d = Some v.
  Proof.
    intros m le x f ty ch d v Hf Ha Hd Hx H.
    pose proof (ev_pf _ _ _ _ _ _ _ _ _ _ _ Hf Ha Hx H) as L. cbn [Mem.loadv] in L.
    rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in L by (rewrite CollWalk.maxu; lia). exact L.
  Qed.

  (* a function's body run, with its result *)
  Lemma fentry_r : forall f m vargs t m' vr,
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vr -> fn_vars f = [] ->
    exists le le' out, bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le
      /\ exec_stmt function_entry2 ge empty_env le m (fn_body f) t le' m' out
      /\ outcome_result_value out (fn_return f) vr m'.
  Proof.
    intros f m vargs t m' vr H Hv.
    remember (Internal f) as fd eqn:Efd.
    destruct H as [mm ff va tt ee lea leb mm1 mm2 oo vv mm3 Hfe Hx Hor Hfr | ];
      [ injection Efd as Eff; subst ff | discriminate Efd ].
    destruct Hfe as [_ _ _ Hav Hb].
    rewrite Hv in Hav. inversion Hav; subst ee mm1.
    cbn in Hfr. injection Hfr as <-. eauto 6.
  Qed.

  (* ---- mario_get_collided_object, walked ---- *)
  Hypothesis Hncoll : exists n, Mem.load Mint16signed m0 pb (km * SLOT + 118) = Some (Vint n)
                                /\ 0 <= Int.signed n <= 4.

  Definition RV (m : mem) (it : int) (v : val) : Prop :=
    exists k, coll_at k /\ v = Vptr pb (Ptrofs.repr (k * SLOT))
      /\ Mem.load Mint32 m pb (k * SLOT + 304) = Some (Vint it).

  Notation tObj := (tptr (Tstruct INT._Object noattr)).

  Definition mg_body : statement :=
    match fn_body INT.f_mario_get_collided_object with
    | Ssequence (Ssequence _ (Sloop b _)) _ => b
    | _ => Sskip
    end.

  Lemma mg_shape : fn_body INT.f_mario_get_collided_object =
    Ssequence (Ssequence (Sset INT._i (Econst_int (Int.repr 0) tint))
                         (Sloop mg_body (Sset INT._i (Ebinop Oadd (Etempvar INT._i tint)
                                                       (Econst_int (Int.repr 1) tint) tint))))
              (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))).
  Proof. reflexivity. Qed.

  (* the entries before z were looked at and missed *)
  Definition Miss (m : mem) (it : int) (z : Z) : Prop :=
    forall j k, 0 <= j < z -> j < 4 -> 0 <= k < NSL ->
      Mem.load Mint32 m0 pb (km * SLOT + 120 + 4 * j) = Some (Vptr pb (Ptrofs.repr (k * SLOT))) ->
      Mem.load Mint32 m pb (k * SLOT + 304) <> Some (Vint it).

  (* no collided object has type it *)
  Definition NoHit (m : mem) (it : int) : Prop :=
    forall k, coll_at k -> Mem.load Mint32 m pb (k * SLOT + 304) <> Some (Vint it).

  Lemma slot_inj : forall k k', 0 <= k < NSL -> 0 <= k' < NSL ->
    Ptrofs.repr (k * SLOT) = Ptrofs.repr (k' * SLOT) -> k = k'.
  Proof.
    intros k k' Hk Hk' E. apply (f_equal Ptrofs.unsigned) in E.
    rewrite !Ptrofs.unsigned_repr in E by (rewrite CollWalk.maxu; unfold SLOT, NSL in *; lia).
    unfold SLOT in E. lia.
  Qed.

  Definition LIg (it : int) (m : mem) (le : temp_env) : Prop :=
    le ! INT._m = Some (Vptr bm Ptrofs.zero) /\ le ! INT._interactType = Some (Vint it)
    /\ exists i, le ! INT._i = Some (Vint i) /\ 0 <= Int.signed i <= 4 /\ Miss m it (Int.signed i).

  Lemma mo_val : forall m le v, Inv m -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge empty_env le m (Efield (Ederef (Etempvar INT._m (tptr (Tstruct INT._MarioState noattr)))
                                          (Tstruct INT._MarioState noattr)) INT._marioObj tObj) v ->
    v = Vptr pb (Ptrofs.repr (km * SLOT)).
  Proof.
    intros m le v HI Hm H.
    pose proof (ev_mf m le INT._m INT._marioObj tObj Mint32 136 v fo_mobj eq_refl ltac:(lia) Hm H) as L.
    rewrite (inv_mo m HI) in L. congruence.
  Qed.

  Local Ltac kill_r :=
    try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end);
    try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end).

  (* o->collidedObjs[i], read (o a temp, i an int temp) *)
  Lemma ev_coll_i : forall m le x i v k0, 0 <= k0 < NSL ->
    le ! x = Some (Vptr pb (Ptrofs.repr (k0 * SLOT))) -> le ! INT._i = Some (Vint i) -> 0 <= Int.signed i < 4 ->
    eval_expr ge empty_env le m
      (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar x tObj) (Tstruct INT._Object noattr)) INT._collidedObjs (tarray tObj 4))
         (Etempvar INT._i tint) (tptr tObj)) tObj) v ->
    Mem.load Mint32 m pb (k0 * SLOT + 120 + 4 * Int.signed i) = Some v.
  Proof.
    intros m le x i v k0 Hk Hx Hi Hr H.
    apply RealFrameValue.eval_expr_Ederef_load in H as (loc & ofs & bf & L & D).
    inv L.
    match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply ev_binop in Hb; destruct Hb as (v1 & v2 & E1 & E2 & E3) end.
    apply ev_temp in E2. rewrite Hi in E2. injection E2 as <-.
    inv E1. cbn [typeof] in E3.
    match goal with H0 : deref_loc _ _ _ _ _ _ |- _ => inv H0 end; kill_r.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      destruct (lv_fld ge empty_env m le x INT._Object INT._collidedObjs _ _ _ _ 120 fo_colls Hl) as (o0 & Hx' & -> & _) end.
    rewrite Hx in Hx'. injection Hx' as <-.
    cbn in E3. injection E3 as <- <-.
    inv D; kill_r.
    match goal with Hm : access_mode _ = By_value ?c, Hl : Mem.loadv ?c _ _ = Some _ |- _ =>
      cbn in Hm; injection Hm as <-; cbn [Mem.loadv] in Hl end.
    change (k0 * SLOT) with (k0 * CollWalk.OW.OSZ) in *.
    rewrite CollWalk.coll_ofs in * by (unfold CollWalk.OW.NSLOT, NSL in *; lia).
    replace (k0 * CollWalk.OW.OSZ + 120 + 4 * Int.signed i)
      with (k0 * CollWalk.OW.OSZ + (120 + 4 * Int.signed i)) by lia.
    assumption.
  Qed.

  (* o->rawData.as{S,U}32[idx], read *)
  Lemma ev_raw : forall m le x fu ety idx v,
    (forall co, (genv_cenv ge) ! INT.__764 = Some co -> union_field_offset ge fu (co_members co) = OK (0, Full)) ->
    In ety [tint; tuint] -> 0 <= idx < 80 ->
    eval_expr ge empty_env le m
      (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar x tObj) (Tstruct INT._Object noattr))
          INT._rawData (Tunion INT.__764 noattr)) fu (tarray ety 80))
         (Econst_int (Int.repr idx) tint) (tptr ety)) ety) v ->
    exists b0 o0, le ! x = Some (Vptr b0 o0) /\
      (forall k0, 0 <= k0 < NSL -> b0 = pb -> o0 = Ptrofs.repr (k0 * SLOT) ->
         Mem.load Mint32 m pb (k0 * SLOT + (136 + 4 * idx)) = Some v).
  Proof.
    intros m le x fu ety idx v Hu Hty Hidx H.
    apply RealFrameValue.eval_expr_Ederef_load in H as (loc & ofs & bf & L & D).
    destruct (CollWalk.lv_rawk lp H12 m le x fu ety idx loc ofs bf Hu L) as (b0 & o0 & Hx & -> & Hs).
    exists b0, o0. split; [ exact Hx | ].
    intros k0 Hk0 -> ->.
    destruct (CollWalk.raw_k lp pb loc k0 idx ofs m ety ltac:(unfold CollWalk.OW.NSLOT, NSL in *; lia) Hidx Hty Hs)
      as (-> & Eo).
    assert (Ham : access_mode ety = By_value Mint32) by (destruct Hty as [<- | [<- | []]]; reflexivity).
    inv D; try congruence.
    match goal with Hm : access_mode _ = By_value ?c, Hl : Mem.loadv ?c _ _ = Some _ |- _ =>
      rewrite Ham in Hm; injection Hm as <-; cbn [Mem.loadv] in Hl; rewrite Eo in Hl end.
    assumption.
  Qed.

  Lemma ufo_s : forall co, (genv_cenv ge) ! INT.__764 = Some co ->
    union_field_offset ge INT._asS32 (co_members co) = OK (0, Full).
  Proof. exact (CollWalk.ufo_s32 lp H12). Qed.
  Lemma ufo_u : forall co, (genv_cenv ge) ! INT.__764 = Some co ->
    union_field_offset ge INT._asU32 (co_members co) = OK (0, Full).
  Proof. exact (CollWalk.ufo_u32 lp H12). Qed.

  Lemma mg_pure : CollWalk.pure mg_body = true.
  Proof. reflexivity. Qed.

  Lemma brk_inv : forall le m t le' m' out,
    exec_stmt function_entry2 ge empty_env le m Sbreak t le' m' out -> m' = m /\ le' = le /\ out = Out_break.
  Proof. intros. inv H. auto. Qed.

  Lemma set_normal : forall le m x a t le' m' out,
    exec_stmt function_entry2 ge empty_env le m (Sset x a) t le' m' out -> out = Out_normal.
  Proof. intros. inv H. reflexivity. Qed.

  (* one round of the search loop *)
  Lemma mg_iter : forall it le m t le1 m1 out1, Inv m -> LIg it m le ->
    exec_stmt function_entry2 ge empty_env le m mg_body t le1 m1 out1 ->
    m1 = m /\
    ((out1 = Out_normal /\ le1 ! INT._m = Some (Vptr bm Ptrofs.zero)
        /\ le1 ! INT._interactType = Some (Vint it)
        /\ exists i, le1 ! INT._i = Some (Vint i) /\ 0 <= Int.signed i < 4 /\ Miss m it (Int.signed i + 1))
     \/ (out1 = Out_break /\ NoHit m it)
     \/ exists v, out1 = Out_return (Some (v, tObj)) /\ RV m it v).
  Proof.
    intros it le m t le1 m1 out1 HI (Hm & Hit & i & Hi & Hir & Hmiss) H.
    split; [ exact (CollWalk.pure_mem _ _ _ _ _ _ _ _ _ H mg_pure) | ].
    pose proof (CollWalk.pure_mem _ _ _ _ _ _ _ _ _ H mg_pure) as Em. subst m1.
    unfold mg_body in H. cbn [INT.f_mario_get_collided_object fn_body] in H.
    destruct Hncoll as (n & Ln & Hn).
    assert (Ln' : Mem.load Mint16signed m pb (km * SLOT + 118) = Some (Vint n)).
    { apply (inv_slot m Mint16signed km 118 _ HI ltac:(lia) ltac:(cbn; unfold SLOT; lia)); [ | exact Ln ].
      intros j Hj. left. split; [ reflexivity | cbv [size_chunk] in Hj; lia ]. }
    apply seq_inv in H as [(t1 & le2 & m2 & t2 & H1 & H2) | (H1 & Hn1)].
    - (* the guard passed *)
      apply seq_inv in H1 as [(t3 & le3 & m3 & t4 & Ha & Hb) | (Ha & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Ha)) ].
      apply set_inv in Ha as (v3 & Ev3 & -> & -> & _).
      pose proof (mo_val m le v3 HI Hm Ev3) as ->.
      apply seq_inv in Hb as [(t5 & le5 & m5 & t6 & Hc & Hd) | (Hc & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Hc)) ].
      apply set_inv in Hc as (v4 & Ev4 & -> & -> & _).
      pose proof (ev_pf m _ INT._t'3 INT._Object INT._numCollidedObjs tshort Mint16signed 118 _ _ v4 fo_ncoll eq_refl (PTree.gss _ _ _) Ev4) as L4.
      cbn [Mem.loadv] in L4. rewrite u_sl in L4 by (unfold SLOT; lia). rewrite Ln' in L4.
      injection L4 as <-.
      apply if_inv in Hd as (vc & bc & Ec & Bc & Hd).
      apply ev_binop in Ec as (x1 & x2 & X1 & X2 & Xs).
      apply ev_temp in X1. apply ev_temp in X2.
      rewrite PTree.gso in X1 by (vm_compute; discriminate). rewrite PTree.gso in X1 by (vm_compute; discriminate).
      rewrite Hi in X1. injection X1 as <-. rewrite PTree.gss in X2. injection X2 as <-.
      cbn in Xs. injection Xs as <-.
      destruct bc; [ | apply brk_inv in Hd as (_ & _ & E); discriminate E ].
      cbn in Bc. destruct (Int.lt i n) eqn:Elt; cbn in Bc; [ | discriminate Bc ].
      assert (Hin : Int.signed i < Int.signed n) by (unfold Int.lt in Elt; destruct (zlt _ _); [ lia | discriminate Elt ]).
      apply skip_inv in Hd as (-> & -> & _).
      apply seq_inv in H2 as [(t7 & le7 & m7 & t8 & He & Hf) | (He & Hn')].
      2: { exfalso. apply seq_inv in He as [(? & ? & ? & ? & He1 & He2) | (He1 & Hn2)].
           - exact (Hn' (set_normal _ _ _ _ _ _ _ _ He2)).
           - exact (Hn2 (set_normal _ _ _ _ _ _ _ _ He1)). }
      apply seq_inv in He as [(t9 & le9 & m9 & t10 & Hg & Hh) | (Hg & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Hg)) ].
      apply set_inv in Hg as (v2 & Ev2 & -> & -> & _).
      assert (Hm4 : (PTree.set INT._t'4 (Vint n) (PTree.set INT._t'3 (Vptr pb (Ptrofs.repr (km * SLOT))) le)) ! INT._m
                    = Some (Vptr bm Ptrofs.zero)) by (le_simp; exact Hm).
      pose proof (mo_val m _ v2 HI Hm4 Ev2) as ->.
      apply set_inv in Hh as (vo & Evo & -> & -> & _).
      assert (Hi2 : (PTree.set INT._t'2 (Vptr pb (Ptrofs.repr (km * SLOT)))
                      (PTree.set INT._t'4 (Vint n) (PTree.set INT._t'3 (Vptr pb (Ptrofs.repr (km * SLOT))) le)))
                    ! INT._i = Some (Vint i)) by (le_simp; exact Hi).
      pose proof (ev_coll_i m _ _ i vo km Hkm (PTree.gss _ _ _) Hi2 ltac:(lia) Evo) as Lo.
      (* the cell is Mario's, protected *)
      assert (Lo0 : Mem.load Mint32 m0 pb (km * SLOT + 120 + 4 * Int.signed i) = Some vo).
      { apply (inv_load_back m Mint32 _ _ _ HI Plt_pb); [ | exact Lo ].
        intros j Hj. replace j with (km * SLOT + (j - km * SLOT)) by lia.
        apply nfp_slot; [ cbv [size_chunk] in Hj; unfold SLOT in *; lia | left; split; [ reflexivity | cbv [size_chunk] in Hj; lia ] ]. }
      apply seq_inv in Hf as [(t11 & le11 & m11 & t12 & Hs1 & Hs2) | (Hs1 & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Hs1)) ].
      apply set_inv in Hs1 as (v1 & Ev1 & -> & -> & _).
      destruct (ev_raw m _ INT._object INT._asU32 tuint 42 v1 ufo_u ltac:(cbn; tauto) ltac:(lia) Ev1) as (b0 & o0 & Hob & Lr).
      rewrite PTree.gss in Hob. injection Hob as ->.
      destruct (Hcl (Int.signed i) _ ltac:(lia) Lo0) as [E0 | (k & Hk & Hkne & E0)]; [ discriminate E0 | ].
      injection E0 as -> ->.
      assert (Hca : coll_at k) by (split; [ exact Hk | exists n, (Int.signed i); repeat split; try assumption; lia ]).
      specialize (Lr k Hk eq_refl eq_refl).
      destruct (Htypes k Hca) as (ty & Lty & _).
      assert (Lty' : Mem.load Mint32 m pb (k * SLOT + 304) = Some (Vint ty)).
      { apply (inv_slot m Mint32 k 304 _ HI ltac:(lia) ltac:(cbv [size_chunk]; unfold SLOT; lia)); [ | exact Lty ].
        intros j Hj. right. left. split; [ exact Hca | cbv [size_chunk] in Hj; lia ]. }
      replace (k * SLOT + (136 + 4 * 42)) with (k * SLOT + 304) in Lr by lia.
      rewrite Lty' in Lr. injection Lr as <-.
      apply if_inv in Hs2 as (vc2 & bc2 & Ec2 & Bc2 & Hs2).
      apply ev_binop in Ec2 as (y1 & y2 & Y1 & Y2 & Ys).
      apply ev_temp in Y1. apply ev_temp in Y2.
      rewrite PTree.gss in Y1. injection Y1 as <-.
      rewrite PTree.gso in Y2 by (vm_compute; discriminate).
      rewrite PTree.gso in Y2 by (vm_compute; discriminate).
      rewrite PTree.gso in Y2 by (vm_compute; discriminate).
      rewrite PTree.gso in Y2 by (vm_compute; discriminate).
      rewrite PTree.gso in Y2 by (vm_compute; discriminate).
      rewrite Hit in Y2. injection Y2 as <-.
      cbn in Ys. injection Ys as <-.
      destruct (Int.eq ty it) eqn:Eq; cbn in Bc2; injection Bc2 as <-.
      + (* found: return the object *)
        apply ret_inv in Hs2 as (_ & vr & Evr & ->).
        apply ev_temp in Evr. rewrite PTree.gso in Evr by (vm_compute; discriminate).
        rewrite PTree.gss in Evr. injection Evr as <-.
        right. right. exists (Vptr pb (Ptrofs.repr (k * SLOT))). split; [ reflexivity | ].
        exists k. split; [ exact Hca | split; [ reflexivity | ] ].
        pose proof (Int.eq_spec ty it) as Es. rewrite Eq in Es. subst ty. exact Lty'.
      + apply skip_inv in Hs2 as (_ & -> & ->).
        left. split; [ reflexivity | ].
        split; [ le_simp; exact Hm | ]. split; [ le_simp; exact Hit | ].
        exists i. split; [ le_simp; exact Hi | split; [ lia | ] ].
        intros j k' Hj Hj4 Hk' Lj. destruct (Z.eq_dec j (Int.signed i)) as [-> | Nj].
        * rewrite Lo0 in Lj. assert (Ek : k = k') by (apply slot_inj; [ exact Hk | exact Hk' | congruence ]). subst k'.
          rewrite Lty'. intros E. injection E as E. subst ty. rewrite Int.eq_true in Eq. discriminate Eq.
        * apply (Hmiss j k'); [ lia | lia | exact Hk' | exact Lj ].
    - (* the guard failed: break, and every entry was missed *)
      right. left.
      apply seq_inv in H1 as [(t3 & le3 & m3 & t4 & Ha & Hb) | (Ha & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Ha)) ].
      apply set_inv in Ha as (v3 & Ev3 & -> & -> & _).
      pose proof (mo_val m le v3 HI Hm Ev3) as ->.
      apply seq_inv in Hb as [(t5 & le5 & m5 & t6 & Hc & Hd) | (Hc & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Hc)) ].
      apply set_inv in Hc as (v4 & Ev4 & -> & -> & _).
      pose proof (ev_pf m _ INT._t'3 INT._Object INT._numCollidedObjs tshort Mint16signed 118 _ _ v4 fo_ncoll eq_refl (PTree.gss _ _ _) Ev4) as L4.
      cbn [Mem.loadv] in L4. rewrite u_sl in L4 by (unfold SLOT; lia). rewrite Ln' in L4.
      injection L4 as <-.
      apply if_inv in Hd as (vc & bc & Ec & Bc & Hd).
      apply ev_binop in Ec as (x1 & x2 & X1 & X2 & Xs).
      apply ev_temp in X1. apply ev_temp in X2.
      rewrite PTree.gso in X1 by (vm_compute; discriminate). rewrite PTree.gso in X1 by (vm_compute; discriminate).
      rewrite Hi in X1. injection X1 as <-. rewrite PTree.gss in X2. injection X2 as <-.
      cbn in Xs. injection Xs as <-.
      destruct bc; [ apply skip_inv in Hd as (_ & _ & E); exfalso; exact (Hn1 E) | ].
      apply brk_inv in Hd as (_ & _ & E). split; [ exact E | ].
      cbn in Bc. destruct (Int.lt i n) eqn:Elt; cbn in Bc; [ discriminate Bc | ].
      assert (Hge : Int.signed n <= Int.signed i)
        by (unfold Int.lt in Elt; destruct (zlt _ _); [ discriminate Elt | lia ]).
      intros k (Hk & n' & j & Ln2 & Hj & Hj4 & Lj).
      rewrite Ln in Ln2. injection Ln2 as <-.
      apply (Hmiss j k); [ lia | lia | exact Hk | exact Lj ].
  Qed.

  Definition mg_incr : statement :=
    Sset INT._i (Ebinop Oadd (Etempvar INT._i tint) (Econst_int (Int.repr 1) tint) tint).

  Lemma incr_ok : forall it le m t le' m' out, LIg it m le ->
    (exists i, le ! INT._i = Some (Vint i) /\ 0 <= Int.signed i < 4 /\ Miss m it (Int.signed i + 1)) ->
    exec_stmt function_entry2 ge empty_env le m mg_incr t le' m' out ->
    m' = m /\ out = Out_normal /\ LIg it m le'.
  Proof.
    intros it le m t le' m' out (Hm & Hit & _) (i & Hi & Hr & Hms) H.
    apply set_inv in H as (v & Ev & -> & -> & ->).
    apply ev_binop in Ev as (x1 & x2 & X1 & X2 & Xs).
    apply ev_temp in X1. rewrite Hi in X1. injection X1 as <-. apply ev_const in X2. subst x2.
    cbn in Xs. injection Xs as <-.
    split; [ reflexivity | split; [ reflexivity | ] ].
    split; [ le_simp; exact Hm | split; [ le_simp; exact Hit | ] ].
    exists (Int.add i (Int.repr 1)). split; [ apply PTree.gss | ].
    rewrite Int.add_signed. rewrite (Int.signed_repr 1) by (cbn; lia).
    rewrite Int.signed_repr by (cbn; lia). split; [ lia | exact Hms ].
  Qed.

  Lemma mg_loop : forall it le m t le' m' out, Inv m -> LIg it m le ->
    exec_stmt function_entry2 ge empty_env le m (Sloop mg_body mg_incr) t le' m' out ->
    m' = m /\ ((out = Out_normal /\ NoHit m it) \/ exists v, out = Out_return (Some (v, tObj)) /\ RV m it v).
  Proof.
    intros it le m t le' m' out HI HL H.
    remember (Sloop mg_body mg_incr) as S eqn:ES.
    remember empty_env as e eqn:Ee.
    revert HI HL. induction H; intros HI HL; try discriminate ES; injection ES as E1 E2; subst.
    - (* stop1: the round broke or returned *)
      match goal with Hb : exec_stmt _ _ _ _ _ mg_body _ _ _ _, Ho : out_break_or_return _ _ |- _ =>
        destruct (mg_iter _ _ _ _ _ _ _ HI HL Hb) as (-> & [(-> & _) | [(-> & Hnh) | (v & -> & Hv)]]);
        inv Ho end.
      + split; [ reflexivity | left; split; [ reflexivity | exact Hnh ] ].
      + split; [ reflexivity | right; eexists; split; [ reflexivity | eassumption ] ].
    - (* stop2: the increment cannot stop *)
      match goal with Hb : exec_stmt _ _ _ _ _ mg_incr _ _ _ _, Ho : out_break_or_return _ _ |- _ =>
        apply set_inv in Hb as (_ & _ & _ & _ & ->); inv Ho end.
    - (* another round *)
      match goal with Hb : exec_stmt _ _ _ _ _ mg_body _ _ _ _, Hnc : out_normal_or_continue _,
                      Hc : exec_stmt _ _ _ _ _ mg_incr _ _ _ _ |- _ =>
        destruct (mg_iter _ _ _ _ _ _ _ HI HL Hb) as (-> & [(_ & Hm1 & Hit1 & i1 & Hi1 & Hr1 & Hms1) | [(-> & _) | (v & -> & _)]]);
        [ | inv Hnc | inv Hnc ];
        assert (HL1 : LIg it m le1) by (split; [ exact Hm1 | split; [ exact Hit1 | exists i1; split; [ exact Hi1 | split; [ lia | intros j k Hj; apply Hms1; lia ] ] ] ]);
        destruct (incr_ok _ _ _ _ _ _ _ HL1 (ex_intro _ i1 (conj Hi1 (conj Hr1 Hms1))) Hc) as (-> & _ & HL2)
      end.
      eapply IHexec_stmt3; eauto.
  Qed.

  Lemma mgco_ok : forall m it t m' vr, Inv m ->
    eval_funcall function_entry2 ge m (Internal INT.f_mario_get_collided_object)
      [Vptr bm Ptrofs.zero; Vint it] t m' vr ->
    m' = m /\ ((vr = Vint Int.zero /\ NoHit m it) \/ RV m it vr).
  Proof.
    intros m it t m' vr HI H.
    destruct (fentry_r _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & Ho).
    cbn [fn_params INT.f_mario_get_collided_object bind_parameter_temps] in Hb. injection Hb as <-.
    rewrite mg_shape in Hx.
    cbn [fn_return INT.f_mario_get_collided_object] in Ho.
    set (le0 := PTree.set INT._interactType (Vint it)
                  (PTree.set INT._m (Vptr bm Ptrofs.zero)
                     (create_undef_temps (fn_temps INT.f_mario_get_collided_object)))) in Hx.
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & H2) | (H1 & Hn)].
    - apply seq_inv in H1 as [(t3 & le3 & m3 & t4 & Ha & Hl) | (Ha & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Ha)) ].
      apply set_inv in Ha as (v0 & Ev0 & -> & -> & _). apply ev_const in Ev0. subst v0.
      assert (HL : LIg it m (PTree.set INT._i (Vint (Int.repr 0)) le0)).
      { split; [ le_simp; reflexivity | split; [ le_simp; reflexivity | ] ].
        exists (Int.repr 0). split; [ apply PTree.gss | change (Int.signed (Int.repr 0)) with 0 ].
        split; [ lia | intros j k Hj; lia ]. }
      destruct (mg_loop _ _ _ _ _ _ _ HI HL Hl) as (-> & [(_ & Hnh) | (v & E & _)]); [ | discriminate E ].
      apply ret_inv in H2 as (-> & v & Ev & ->).
      apply ev_cast in Ev as (w & Ew & Cw). apply ev_const in Ew. subst w.
      cbn in Cw. injection Cw as <-.
      destruct Ho as (_ & Ho). cbn in Ho. injection Ho as <-.
      split; [ reflexivity | left; split; [ reflexivity | exact Hnh ] ].
    - apply seq_inv in H1 as [(t3 & le3 & m3 & t4 & Ha & Hl) | (Ha & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Ha)) ].
      apply set_inv in Ha as (v0 & Ev0 & -> & -> & _). apply ev_const in Ev0. subst v0.
      assert (HL : LIg it m (PTree.set INT._i (Vint (Int.repr 0)) le0)).
      { split; [ le_simp; reflexivity | split; [ le_simp; reflexivity | ] ].
        exists (Int.repr 0). split; [ apply PTree.gss | change (Int.signed (Int.repr 0)) with 0 ].
        split; [ lia | intros j k Hj; lia ]. }
      destruct (mg_loop _ _ _ _ _ _ _ HI HL Hl) as (-> & [(E & _) | (v & -> & Hv)]); [ exfalso; exact (Hn E) | ].
      split; [ reflexivity | right ].
      destruct Ho as (_ & Ho). destruct Hv as (k & Hk & -> & Lk).
      cbn in Ho. injection Ho as <-. exists k. auto.
  Qed.

  (* an array global evaluates to its address *)
  Lemma evf_arr : forall m le id ety n v,
    eval_expr ge empty_env le m (Evar id (tarray ety n)) v ->
    exists b, Genv.find_symbol ge id = Some b /\ v = Vptr b Ptrofs.zero.
  Proof.
    intros m le id ety n v H.
    exact (CollWalk.evf ge m le id (tarray ety n) v H eq_refl).
  Qed.

  (* ---- the table, read ---- *)
  Notation tIH := (Tstruct INT._InteractionHandler noattr).

  Lemma add_tab : forall b o i m,
    sem_binary_operation ge Oadd (Vptr b o) (tarray tIH 31) (Vint i) tint m
    = Some (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints i)))).
  Proof.
    intros b o i m. unfold sem_binary_operation, sem_add.
    change (classify_add (tarray tIH 31) tint) with (add_case_pi tIH Signed).
    cbv iota beta. unfold sem_add_ptr_int. rewrite sz_ih. reflexivity.
  Qed.

  Lemma ev_tab : forall m le i fld ty d v, FOK INT._InteractionHandler fld d -> access_mode ty = By_value Mint32 ->
    le ! INT._i = Some (Vint i) ->
    eval_expr ge empty_env le m
      (Efield (Ederef (Ebinop Oadd (Evar INT._sInteractionHandlers (tarray tIH 31))
                                   (Etempvar INT._i tint) (tptr tIH)) tIH) fld ty) v ->
    exists tb, Genv.find_symbol ge INT._sInteractionHandlers = Some tb
      /\ Mem.load Mint32 m tb (Ptrofs.unsigned (Ptrofs.add (Ptrofs.add Ptrofs.zero
              (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints i))) (Ptrofs.repr d))) = Some v.
  Proof.
    intros m le i fld ty d v Hf Ha Hi H.
    apply RealFrameValue.eval_expr_Efield_load in H as (loc & ofs & bf & L & D).
    inv L; [ | match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn in Ht; discriminate Ht end ].
    match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn in Ht; injection Ht as <- <- end.
    match goal with Hc : (genv_cenv ge) ! _ = Some ?co, Hfo : field_offset _ _ _ = OK _ |- _ =>
      rewrite (Hf _ Hc) in Hfo; injection Hfo; intros; subst end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    match goal with Hd : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd end;
      try (match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; discriminate Hm end).
    match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply ev_binop in Hb; destruct Hb as (v1 & v2 & E1 & E2 & E3) end.
    apply ev_temp in E2. rewrite Hi in E2. injection E2 as <-.
    destruct (evf_arr _ _ _ _ _ _ E1) as (tb & Htb & ->).
    cbn [typeof] in E3. rewrite add_tab in E3. injection E3 as <- <-.
    exists tb. split; [ exact Htb | ].
    inv D; try congruence.
    match goal with Hm : access_mode _ = By_value ?c, Hl : Mem.loadv ?c _ _ = Some _ |- _ =>
      rewrite Ha in Hm; injection Hm as <-; exact Hl end.
  Qed.

  Lemma u_tab : forall i d, 0 <= Int.signed i < 31 -> 0 <= d < 8 ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints i)))
                                (Ptrofs.repr d)) = 8 * Int.signed i + d.
  Proof.
    intros i d Hi Hd. unfold Ptrofs.of_ints, Ptrofs.add, Ptrofs.mul.
    assert (E8 : Ptrofs.unsigned (Ptrofs.repr 8) = 8) by (apply Ptrofs.unsigned_repr; rewrite CollWalk.maxu; lia).
    assert (Ei : Ptrofs.unsigned (Ptrofs.repr (Int.signed i)) = Int.signed i)
      by (apply Ptrofs.unsigned_repr; rewrite CollWalk.maxu; lia).
    assert (Ed : Ptrofs.unsigned (Ptrofs.repr d) = d) by (apply Ptrofs.unsigned_repr; rewrite CollWalk.maxu; lia).
    rewrite E8, Ei, Ed, Ptrofs.unsigned_zero.
    rewrite (Ptrofs.unsigned_repr (8 * Int.signed i)) by (rewrite CollWalk.maxu; lia).
    rewrite (Ptrofs.unsigned_repr (0 + 8 * Int.signed i)) by (rewrite CollWalk.maxu; lia).
    apply Ptrofs.unsigned_repr. rewrite CollWalk.maxu; lia.
  Qed.

  Lemma ev_sizeof : forall le m ty' ty v, eval_expr ge empty_env le m (Esizeof ty' ty) v ->
    v = Vptrofs (Ptrofs.repr (sizeof ge ty')).
  Proof. intros. inv H; [ reflexivity | match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end ]. Qed.

  Lemma ev_n31 : forall le m v,
    eval_expr ge empty_env le m (Ecast (Ebinop Odiv (Esizeof (tarray tIH 31) tuint) (Esizeof tIH tuint) tuint) tint) v ->
    v = Vint (Int.repr 31).
  Proof.
    intros le m v H. apply ev_cast in H as (w & Ew & Cw). apply ev_binop in Ew as (a & b & A & B & D).
    apply ev_sizeof in A. apply ev_sizeof in B. subst a b.
    change (sizeof ge (tarray tIH 31)) with (sizeof ge tIH * Z.max 0 31) in D.
    rewrite sz_ih in D. cbn in D. injection D as <-. cbn in Cw. injection Cw as <-. reflexivity.
  Qed.

  (* the table cells, read back to the boot value *)
  Lemma tb_nfp : forall tb ofs, Genv.find_symbol ge INT._sInteractionHandlers = Some tb -> ~ FP tb ofs.
  Proof.
    intros tb ofs Htb. apply (nfp_kept INT._sInteractionHandlers); [ cbn [mpi_kept In]; tauto | exact Htb | | ].
    - exact (sym_ne _ _ _ _ Htb Hbm ltac:(vm_compute; discriminate)).
    - exact (sym_ne _ _ _ _ Htb Hpb ltac:(vm_compute; discriminate)).
  Qed.

  Lemma tab_type : forall m tb i v, Inv m -> Genv.find_symbol ge INT._sInteractionHandlers = Some tb ->
    0 <= Int.signed i < 31 -> Mem.load Mint32 m tb (8 * Int.signed i) = Some v ->
    exists t, v = Vint t /\ nth_error itab_init (2 * Z.to_nat (Int.signed i)) = Some (Init_int32 t).
  Proof.
    intros m tb i v HI Htb Hi L.
    apply (inv_load_back m _ _ _ _ HI (sym_valid _ _ Htb)) in L; [ | intros; apply tb_nfp; exact Htb ].
    destruct (Hitab _ _ _ Htb L) as (kk & d & Eo & Nd & Iv).
    assert (Ek : kk = (2 * Z.to_nat (Int.signed i))%nat) by lia. subst kk.
    destruct (tab_shape (Z.to_nat (Int.signed i)) ltac:(lia)) as (t & h & o & N1 & _).
    rewrite N1 in Nd. injection Nd as <-. cbn in Iv. subst v. eauto.
  Qed.

  Lemma tab_hnd : forall m tb i v, Inv m -> Genv.find_symbol ge INT._sInteractionHandlers = Some tb ->
    0 <= Int.signed i < 31 -> Mem.load Mint32 m tb (8 * Int.signed i + 4) = Some v ->
    exists h o hb, nth_error itab_init (S (2 * Z.to_nat (Int.signed i))) = Some (Init_addrof h o)
      /\ Genv.find_symbol ge h = Some hb /\ v = Vptr hb o.
  Proof.
    intros m tb i v HI Htb Hi L.
    apply (inv_load_back m _ _ _ _ HI (sym_valid _ _ Htb)) in L; [ | intros; apply tb_nfp; exact Htb ].
    destruct (Hitab _ _ _ Htb L) as (kk & d & Eo & Nd & Iv).
    assert (Ek : kk = S (2 * Z.to_nat (Int.signed i))) by lia. subst kk.
    destruct (tab_shape (Z.to_nat (Int.signed i)) ltac:(lia)) as (t & h & o & _ & N2).
    rewrite N2 in Nd. injection Nd as <-. cbn in Iv. destruct Iv as (hb & Hs & ->).
    exists h, o, hb. auto.
  Qed.

  (* ---- the straight-line rest of mario_process_interactions ---- *)
  Inductive SA : expr -> Prop :=
  | sa_var : forall id ty ch, ~ In id mpi_kept -> access_mode ty = By_value ch -> SA (Evar id ty)
  | sa_fld : forall f ty ch d, FOK INT._MarioState f d -> (d = 38 \/ d = 4 \/ d = 168 \/ d = 179) ->
      access_mode ty = By_value ch ->
      SA (Efield (Ederef (Etempvar INT._m (tptr (Tstruct INT._MarioState noattr))) (Tstruct INT._MarioState noattr)) f ty).

  Inductive SS : statement -> Prop :=
  | ss_skip : SS Sskip
  | ss_set : forall x a, x <> INT._m -> x <> INT._o -> SS (Sset x a)
  | ss_asg : forall a1 a2, SA a1 -> SS (Sassign a1 a2)
  | ss_seq : forall a b, SS a -> SS b -> SS (Ssequence a b)
  | ss_if : forall c a b, SS a -> SS b -> SS (Sifthenelse c a b).

  Lemma notkept : forall id, existsb (Pos.eqb id) mpi_kept = false -> ~ In id mpi_kept.
  Proof.
    intros id H Hin. assert (T : existsb (Pos.eqb id) mpi_kept = true).
    { apply existsb_exists. exists id. split; [ exact Hin | apply Pos.eqb_refl ]. }
    congruence.
  Qed.

  Lemma chunk_le8 : forall c, size_chunk c <= 8.
  Proof. destruct c; cbn; lia. Qed.

  Lemma simp_ok : forall le m s t le' m' out, exec_stmt function_entry2 ge empty_env le m s t le' m' out ->
    SS s -> Inv m -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    Inv m' /\ le' ! INT._m = Some (Vptr bm Ptrofs.zero) /\ out = Out_normal
    /\ Mem.load Mint32 m' bm 164 = Mem.load Mint32 m bm 164
    /\ (forall v, le ! INT._o = Some v -> le' ! INT._o = Some v).
  Proof.
    intros le m s t le' m' out H. remember empty_env as e eqn:Ee. revert Ee.
    induction H; intros Ee Hs HI Hm; subst e; inv Hs.
    - auto 6.
    - match goal with Ha : SA _ |- _ => inv Ha end.
      + match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
          apply (lv_gvar ge empty_env m le) in Hl as (Hsy & -> & ->); [ | apply PTree.gempty ] end.
        match goal with As : assign_loc _ _ _ _ _ _ _ _, Ham : access_mode _ = By_value ?c |- _ =>
          apply (store_by_value ge _ _ _ _ _ _ _ c Ham eq_refl) in As end.
        match goal with X : Mem.store _ _ _ _ _ = Some _ |- _ => rename X into As end.
        rewrite Ptrofs.unsigned_zero in As.
        assert (Nb : loc <> bm).
        { intros ->. match goal with Hk : ~ In _ mpi_kept |- _ => apply Hk end.
          rewrite (sym_inj _ _ _ Hsy Hbm). cbn [mpi_kept In]. tauto. }
        split; [ | split; [ exact Hm | split; [ reflexivity | split; [ | auto ] ] ] ].
        * apply (inv_store m _ loc 0 _ _ HI As); [ | left; exact Nb ].
          intros j Hj. right. right. left. eexists. split; [ exact Hsy | assumption ].
        * apply (Mem.load_store_other _ _ _ _ _ _ As). left. exact (not_eq_sym Nb).
      + match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _, Hf : FOK _ _ ?d |- _ =>
          destruct (lv_fld ge empty_env m le INT._m INT._MarioState _ _ _ _ _ d Hf Hl) as (o0 & Hm' & -> & ->) end.
        rewrite Hm in Hm'. injection Hm' as <- <-.
        match goal with As : assign_loc _ _ _ _ _ _ _ _, Ham : access_mode _ = By_value ?c |- _ =>
          apply (store_by_value ge _ _ _ _ _ _ _ c Ham eq_refl) in As; pose proof (chunk_le8 c); pose proof (size_chunk_pos c) end.
        match goal with X : Mem.store _ _ _ _ _ = Some _ |- _ => rename X into As end.
        match goal with Hd : _ = 38 \/ _ |- _ =>
          rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia) end.
        split; [ | split; [ exact Hm | split; [ reflexivity | split; [ | auto ] ] ] ].
        * match goal with Hd : _ = 38 \/ _ |- _ =>
            apply (inv_store m _ bm _ _ _ HI As); [ intros j Hj; left; split; [ reflexivity | unfold bm_prot; lia ] | right; lia ] end.
        * apply (Mem.load_store_other _ _ _ _ _ _ As). right. change (size_chunk Mint32) with 4.
          match goal with Hd : _ = 38 \/ _ |- _ => lia end.
    - split; [ exact HI | split; [ | split; [ reflexivity | split; [ reflexivity | ] ] ] ].
      + rewrite PTree.gso; [ exact Hm | ]. intros E. subst.
        match goal with Hx : ?x <> ?x |- _ => exact (Hx eq_refl) end.
      + intros w Hw. rewrite PTree.gso; [ exact Hw | ]. intros E. subst.
        match goal with Hx : ?x <> ?x |- _ => exact (Hx eq_refl) end.
    - destruct (IHexec_stmt1 eq_refl ltac:(assumption) HI Hm) as (HI1 & Hm1 & _ & L1 & O1).
      destruct (IHexec_stmt2 eq_refl ltac:(assumption) HI1 Hm1) as (HI2 & Hm2 & Ho & L2 & O2).
      rewrite L2, L1. split; [ exact HI2 | split; [ exact Hm2 | split; [ exact Ho | split; [ reflexivity | ] ] ] ].
      intros w Hw. exact (O2 _ (O1 _ Hw)).
    - destruct (IHexec_stmt eq_refl ltac:(assumption) HI Hm) as (_ & _ & E & _). contradiction.
    - apply IHexec_stmt; [ reflexivity | destruct b; assumption | assumption | assumption ].
  Qed.


  Local Ltac ssp :=
    repeat first [ apply ss_seq | apply ss_if | apply ss_skip
                 | (apply ss_set; vm_compute; discriminate)
                 | (apply ss_asg; first [ (eapply sa_var; [ apply notkept; vm_compute; reflexivity | reflexivity ])
                                        | (eapply (sa_fld _ _ _ 38); [ exact fo_inv | lia | reflexivity ])
                                        | (eapply (sa_fld _ _ _ 4); [ exact fo_flags | lia | reflexivity ])
                                        | (eapply (sa_fld _ _ _ 168); [ exact fo_coins | lia | reflexivity ])
                                        | (eapply (sa_fld _ _ _ 179); [ exact fo_heal | lia | reflexivity ]) ]) ].

  (* ---- the handler contracts ---- *)
  (* the footprint is kept, and so is m->collidedObjInteractTypes *)
  Definition hcon (f : function) : Prop :=
    forall m k ty t m' vr, Inv m -> coll_at k ->
      Mem.load Mint32 m pb (k * SLOT + 304) = Some (Vint ty) ->
      eval_funcall function_entry2 ge m (Internal f)
        [Vptr bm Ptrofs.zero; Vint ty; Vptr pb (Ptrofs.repr (k * SLOT))] t m' vr ->
      Inv m' /\ Mem.load Mint32 m' bm 164 = Mem.load Mint32 m bm 164.


  (* ---- interact_coin keeps the contract: PROVED ---- *)
  (* the course is WMotR's (the frame invariant's pin), and it is kept *)
  Hypothesis Hlvl : FfWorld.lvl_w ge m0.

  Lemma course_val : forall m bc v, Inv m -> Genv.find_symbol ge INT._gCurrCourseNum = Some bc ->
    Mem.load Mint16signed m bc 0 = Some v -> v = Vint (Int.repr FfWorld.WMOTR_COURSE).
  Proof.
    intros m bc v HI Hs L.
    assert (L0 := FfWorld.lvl_w_course ge m0 Hlvl bc Hs).
    apply (inv_load m _ _ _ _ HI (sym_valid _ _ Hs)) in L0.
    - congruence.
    - intros i _. apply (nfp_kept LU._gCurrCourseNum); [ cbn [mpi_kept In]; tauto | exact Hs | | ].
      + exact (sym_ne _ _ _ _ Hs Hbm ltac:(vm_compute; discriminate)).
      + exact (sym_ne _ _ _ _ Hs Hpb ltac:(vm_compute; discriminate)).
  Qed.

  Lemma coin_hcon : hcon INT.f_interact_coin.
  Proof.
    intros m k ty tr m' vr HI Hk Lty H.
    destruct (fentry_r _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & _).
    cbn [fn_params INT.f_interact_coin bind_parameter_temps] in Hb. injection Hb as <-.
    cbn [INT.f_interact_coin fn_body] in Hx.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Hm0 : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_simp; reflexivity);
      assert (Ho0 : L ! INT._o = Some (Vptr pb (Ptrofs.repr (k * SLOT)))) by (le_simp; reflexivity);
      generalize dependent L end.
    intros le0 Hx Hm0 Ho0.
    pose proof (proj1 Hk) as Hkr.
    (* m->numCoins += o->oDamageOrCoinValue *)
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & Hx) | (H1 & Hn)].
    2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ H1 ltac:(ssp) HI Hm0) as (_ & _ & E & _). exact (Hn E). }
    destruct (simp_ok _ _ _ _ _ _ _ H1 ltac:(ssp) HI Hm0) as (HI1 & Hm1 & _ & L1 & O1).
    (* m->healCounter += 4 * value *)
    apply seq_inv in Hx as [(t3 & le3 & m3 & t4 & H2 & Hx) | (H2 & Hn)].
    2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ H2 ltac:(ssp) HI1 Hm1) as (_ & _ & E & _). exact (Hn E). }
    destruct (simp_ok _ _ _ _ _ _ _ H2 ltac:(ssp) HI1 Hm1) as (HI3 & Hm3 & _ & L3 & O3).
    pose proof (O3 _ (O1 _ Ho0)) as Ho3.
    (* o->oInteractStatus = INTERACT_STATUS_INTERACTED: a collided slot's cell *)
    apply seq_inv in Hx as [(t5 & le5 & m5 & t6 & H3 & Hx) | (H3 & Hn)].
    2: { exfalso. apply assign_inv in H3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E). }
    apply assign_inv in H3 as (b2 & o2 & bf2 & w & v & Hl & _ & _ & As & -> & _).
    destruct (CollWalk.lv_rawk lp H12 m3 le3 INT._o INT._asS32 tint 43 b2 o2 bf2 ufo_s Hl)
      as (b0 & o0 & Hx0 & -> & Hs).
    rewrite Ho3 in Hx0. injection Hx0 as <- <-.
    destruct (CollWalk.raw_k lp pb b2 k 43 o2 m3 tint ltac:(unfold CollWalk.OW.NSLOT, NSL in *; lia)
                ltac:(lia) ltac:(cbn; tauto) Hs) as (-> & Eo).
    apply (store_by_value ge tint _ _ _ _ _ _ Mint32) in As; [ | reflexivity | reflexivity ].
    rewrite Eo in As.
    assert (HI5 : Inv m5).
    { apply (inv_store m3 Mint32 pb _ _ m5 HI3 As); [ | left; exact (not_eq_sym bm_pb) ].
      intros j Hj. cbv [size_chunk] in Hj. right. left. split; [ reflexivity | ].
      exists k. split; [ right; exact Hk | ].
      unfold CollWalk.OW.OSZ, SLOT in *. split; [ lia | ].
      unfold slot_prot. intros [[_ X] | [[_ X] | [X | X]]]; lia. }
    assert (L5 : Mem.load Mint32 m5 bm 164 = Mem.load Mint32 m3 bm 164).
    { apply (Mem.load_store_other _ _ _ _ _ _ As). left. exact bm_pb. }
    (* the 100-coin star: dead, the course is 23 *)
    assert (SD : forall t9 le9 m9 out9, exec_stmt function_entry2 ge empty_env le3 m5
                   (match fn_body INT.f_interact_coin with
                    | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence d _))) => d | _ => Sskip end)
                   t9 le9 m9 out9 -> m9 = m5 /\ out9 = Out_normal).
    { intros t9 le9 m9 out9 Hd. cbn [INT.f_interact_coin fn_body] in Hd.
      apply seq_inv in Hd as [(ta & lea & ma & tb & X3 & IF4) | (X3 & Hn)].
      2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ X3 ltac:(ssp) HI5 Hm3) as (_ & _ & E & _). exact (Hn E). }
      apply seq_inv in X3 as [(tc & lec & mc & td & X2 & IF3) | (X2 & Hn)].
      2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ X2 ltac:(ssp) HI5 Hm3) as (_ & _ & E & _). exact (Hn E). }
      apply seq_inv in X2 as [(te & lee & me & tf & X1 & IF2) | (X1 & Hn)].
      2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ X1 ltac:(ssp) HI5 Hm3) as (_ & _ & E & _). exact (Hn E). }
      apply seq_inv in X1 as [(tg & leg & mg & th & S7 & IF1) | (S7 & Hn)].
      2: { exfalso. exact (Hn (set_normal _ _ _ _ _ _ _ _ S7)). }
      apply set_inv in S7 as (v7 & Ev7 & -> & -> & _).
      destruct (CollWalk.evg ge m5 _ _ _ _ Mint16signed Ev7 eq_refl) as (bc & Hbc & L7).
      cbn [Mem.loadv] in L7. rewrite Ptrofs.unsigned_zero in L7.
      pose proof (course_val m5 bc _ HI5 Hbc L7) as ->.
      apply if_inv in IF1 as (c1 & b1 & Ec1 & Bc1 & IF1).
      apply ev_binop in Ec1 as (y1 & y2 & Y1 & Y2 & Ys). apply ev_temp in Y1. rewrite PTree.gss in Y1.
      injection Y1 as <-. apply ev_const in Y2. subst y2.
      cbn in Ys. injection Ys as <-. cbn in Bc1. injection Bc1 as <-.
      apply seq_inv in IF1 as [(ti & lei & mi & tj & S8 & S1) | (S8 & Hn)];
        [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ S8)) ].
      apply set_inv in S8 as (v8 & Ev8 & -> & -> & _).
      destruct (CollWalk.evg ge m5 _ _ _ _ Mint16signed Ev8 eq_refl) as (bc' & Hbc' & L8).
      cbn [Mem.loadv] in L8. rewrite Ptrofs.unsigned_zero in L8.
      pose proof (course_val m5 bc' _ HI5 Hbc' L8) as ->.
      apply set_inv in S1 as (v1 & Ev1 & -> & -> & _).
      apply ev_cast in Ev1 as (z & Ez & Cz). apply ev_binop in Ez as (z1 & z2 & Z1 & Z2 & Zs).
      apply ev_temp in Z1. rewrite PTree.gss in Z1. injection Z1 as <-. apply ev_const in Z2. subst z2.
      cbn in Zs. injection Zs as <-. cbn in Cz. injection Cz as <-.
      apply if_inv in IF2 as (c2 & b2 & Ec2 & Bc2 & IF2).
      apply ev_temp in Ec2. rewrite PTree.gss in Ec2. injection Ec2 as <-. cbn in Bc2. injection Bc2 as <-.
      apply set_inv in IF2 as (v2 & Ev2 & -> & -> & _). apply ev_const in Ev2. subst v2.
      apply if_inv in IF3 as (c3 & b3 & Ec3 & Bc3 & IF3).
      apply ev_temp in Ec3. rewrite PTree.gss in Ec3. injection Ec3 as <-. cbn in Bc3. injection Bc3 as <-.
      apply set_inv in IF3 as (v3 & Ev3 & -> & -> & _). apply ev_const in Ev3. subst v3.
      apply if_inv in IF4 as (c4 & b4 & Ec4 & Bc4 & IF4).
      apply ev_temp in Ec4. rewrite PTree.gss in Ec4. injection Ec4 as <-. cbn in Bc4. injection Bc4 as <-.
      apply skip_inv in IF4 as (-> & _ & ->). auto. }
    apply seq_inv in Hx as [(t7 & le7 & m7 & t8 & H4 & Hx) | (H4 & Hn)].
    2: { exfalso. destruct (SD _ _ _ _ H4) as (_ & E). exact (Hn E). }
    destruct (SD _ _ _ _ H4) as (-> & _).
    apply ret_inv in Hx as (-> & _).
    split; [ exact HI5 | rewrite L5, L3, L1; reflexivity ].
  Qed.

  Hypothesis Hc_cannon : hcon INT.f_interact_cannon_base.
  Hypothesis Hc_pole : hcon INT.f_interact_pole.
  Hypothesis Hc_breakable : hcon INT.f_interact_breakable.
  Hypothesis Hc_cap : hcon INT.f_interact_cap.
  Hypothesis Hc_text : hcon INT.f_interact_text.

  (* m->collidedObjInteractTypes names only types a collided object has *)
  Variable c0 : int.
  Hypothesis Hc0 : Mem.load Mint32 m0 bm 164 = Some (Vint c0).
  Hypothesis Hcit : forall j t, nth_error itab_init (2 * j) = Some (Init_int32 t) ->
    Int.and c0 t <> Int.zero ->
    exists k, coll_at k /\ Mem.load Mint32 m0 pb (k * SLOT + 304) = Some (Vint t).

  Definition cit_ok (m : mem) : Prop :=
    exists c, Mem.load Mint32 m bm 164 = Some (Vint c) /\ Int.and c (Int.not c0) = Int.zero.

  Lemma cit_ok0 : cit_ok m0.
  Proof. exists c0. split; [ exact Hc0 | ]. rewrite Int.and_not_self. reflexivity. Qed.

  Lemma fun_int : forall id f, (prog_defmap INT.prog) ! id = Some (Gfun (Internal f)) ->
    forall b fd, Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    fd = Internal f.
  Proof. intros id f Hdm. exact (ObjPhase.fun_of lp _ _ _ (linked12_LO_int lp H12) Hdm). Qed.

  (* the live handler a WMotR type dispatches to keeps the contract *)
  Lemma live_call : forall m k t h hb fd t' m' vr,
    In (Int.unsigned t, h) live_h -> Genv.find_symbol ge h = Some hb ->
    Genv.find_funct ge (Vptr hb Ptrofs.zero) = Some fd ->
    Inv m -> coll_at k -> Mem.load Mint32 m pb (k * SLOT + 304) = Some (Vint t) ->
    eval_funcall function_entry2 ge m fd [Vptr bm Ptrofs.zero; Vint t; Vptr pb (Ptrofs.repr (k * SLOT))] t' m' vr ->
    Inv m' /\ Mem.load Mint32 m' bm 164 = Mem.load Mint32 m bm 164.
  Proof.
    intros m k t h hb fd t' m' vr Hin Hs Hf HI Hk Lt Hx.
    unfold live_h in Hin. cbn [In] in Hin.
    destruct Hin as [E | [E | [E | [E | [E | [E | []]]]]]]; injection E as _ <-.
    - rewrite (fun_int _ _ dm_coin _ _ Hs Hf) in Hx. exact (coin_hcon _ _ _ _ _ _ HI Hk Lt Hx).
    - rewrite (fun_int _ _ dm_cannon _ _ Hs Hf) in Hx. exact (Hc_cannon _ _ _ _ _ _ HI Hk Lt Hx).
    - rewrite (fun_int _ _ dm_pole _ _ Hs Hf) in Hx. exact (Hc_pole _ _ _ _ _ _ HI Hk Lt Hx).
    - rewrite (fun_int _ _ dm_breakable _ _ Hs Hf) in Hx. exact (Hc_breakable _ _ _ _ _ _ HI Hk Lt Hx).
    - rewrite (fun_int _ _ dm_cap _ _ Hs Hf) in Hx. exact (Hc_cap _ _ _ _ _ _ HI Hk Lt Hx).
    - rewrite (fun_int _ _ dm_text _ _ Hs Hf) in Hx. exact (Hc_text _ _ _ _ _ _ HI Hk Lt Hx).
  Qed.

  (* ---- mario_process_interactions' loop ---- *)
  Lemma ev_unop : forall le m op a ty v, eval_expr ge empty_env le m (Eunop op a ty) v ->
    exists v1, eval_expr ge empty_env le m a v1 /\ sem_unary_operation op v1 (typeof a) m = Some v.
  Proof. intros. inv H; [ eauto | match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end ]. Qed.

  Local Ltac get_le E x v H :=
    match type of E with eval_expr _ _ ?L _ _ _ => assert (H : L ! x = Some v) by (le_simp; assumption) end.

  Definition mpi_loop : statement :=
    match fn_body INT.f_mario_process_interactions with
    | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ (Ssequence _ l) _)) _)) => l
    | _ => Sskip
    end.
  Definition mi_body : statement := match mpi_loop with Sloop b _ => b | _ => Sskip end.
  Definition mi_incr : statement := match mpi_loop with Sloop _ c => c | _ => Sskip end.
  Lemma mpi_loop_shape : mpi_loop = Sloop mi_body mi_incr.
  Proof. reflexivity. Qed.

  Definition LIm (le : temp_env) : Prop :=
    le ! INT._m = Some (Vptr bm Ptrofs.zero)
    /\ exists i, le ! INT._i = Some (Vint i) /\ 0 <= Int.signed i <= 31.

  Lemma mi_iter : forall le m t le1 m1 out1, Inv m -> cit_ok m -> LIm le ->
    exec_stmt function_entry2 ge empty_env le m mi_body t le1 m1 out1 ->
    Inv m1 /\ cit_ok m1 /\ le1 ! INT._m = Some (Vptr bm Ptrofs.zero) /\
    ((out1 = Out_normal /\ exists i, le1 ! INT._i = Some (Vint i) /\ 0 <= Int.signed i < 31)
     \/ out1 = Out_break).
  Proof.
    intros le m tr le1 m1 out1 HI HC (Hm & i & Hi & Hir) H.
    unfold mi_body, mpi_loop in H. cbn [INT.f_mario_process_interactions fn_body] in H.
    apply seq_inv in H as [(t1 & le2 & m2 & t2 & Hg & H) | (Hg & Hn)].
    2: { apply if_inv in Hg as (vc & bc & _ & _ & Hg). destruct bc.
         - apply skip_inv in Hg as (_ & _ & E). exfalso; exact (Hn E).
         - apply brk_inv in Hg as (-> & -> & ->). auto. }
    apply if_inv in Hg as (vc & bc & Ec & Bc & Hg).
    destruct bc; [ | apply brk_inv in Hg as (_ & _ & E); discriminate E ].
    apply skip_inv in Hg as (-> & -> & _).
    apply ev_binop in Ec as (x1 & x2 & X1 & X2 & Xs). apply ev_temp in X1. rewrite Hi in X1. injection X1 as <-.
    apply ev_n31 in X2. subst x2. cbn in Xs. injection Xs as <-.
    cbn in Bc. destruct (Int.lt i (Int.repr 31)) eqn:Elt; cbn in Bc; [ | discriminate Bc ].
    assert (Hi31 : Int.signed i < 31).
    { unfold Int.lt in Elt. rewrite (Int.signed_repr 31) in Elt by (cbn; lia).
      destruct (zlt _ _); [ lia | discriminate Elt ]. }
    (* interactType = sInteractionHandlers[i].interactType: a table type *)
    apply seq_inv in H as [(t3 & le3 & m3 & t4 & Ha & H) | (Ha & Hn)];
      [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ Ha)) ].
    apply set_inv in Ha as (vt & Evt & -> & -> & _).
    destruct (ev_tab m le i INT._interactType tuint 0 vt fo_ity eq_refl Hi Evt) as (tb & Htb & Lt).
    rewrite u_tab in Lt by lia. rewrite Z.add_0_r in Lt.
    destruct (tab_type m tb i vt HI Htb ltac:(lia) Lt) as (t & -> & Nt).
    (* t'14 = m->collidedObjInteractTypes *)
    destruct HC as (c & Lc & Hsub).
    apply seq_inv in H as [(t5 & le5 & m5 & t6 & Hb & H) | (Hb & Hn)];
      [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ Hb)) ].
    apply set_inv in Hb as (v14 & Ev14 & -> & -> & _).
    get_le Ev14 INT._m (Vptr bm Ptrofs.zero) Hm3.
    pose proof (ev_mf m _ INT._m INT._collidedObjInteractTypes tuint Mint32 164 v14 fo_cit eq_refl ltac:(lia) Hm3 Ev14) as L14.
    rewrite Lc in L14. injection L14 as <-.
    apply if_inv in H as (vc2 & bc2 & Ec2 & Bc2 & H).
    apply ev_binop in Ec2 as (y1 & y2 & Y1 & Y2 & Ys). apply ev_temp in Y1. apply ev_temp in Y2.
    getnorm Y1. injection Y1 as <-. getnorm Y2. injection Y2 as <-.
    cbn in Ys. injection Ys as <-.
    assert (HCm : cit_ok m) by (exists c; split; assumption).
    destruct bc2.
    2: { apply skip_inv in H as (-> & -> & ->). split; [ exact HI | split; [ exact HCm | ] ].
         split; [ le_simp; exact Hm | left ].
         split; [ reflexivity | exists i; split; [ le_simp; exact Hi | lia ] ]. }
    assert (Hct : Int.and c t <> Int.zero).
    { intros E. rewrite E in Bc2. cbn in Bc2. discriminate Bc2. }
    (* object = mario_get_collided_object(m, interactType) *)
    apply seq_inv in H as [(t7 & le7 & m7 & t8 & Hc & H) | (Hc & Hn)].
    2: { exfalso. apply seq_inv in Hc as [(? & ? & ? & ? & Hc1 & Hc2) | (Hc1 & Hn1)].
         - exact (Hn (set_normal _ _ _ _ _ _ _ _ Hc2)).
         - apply call_inv in Hc1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E).
           exact (Hn1 E). }
    apply seq_inv in Hc as [(t9 & le9 & m9 & t10 & Hcall & Hso) | (Hcall & Hn)].
    2: { exfalso. apply call_inv in Hcall as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E).
         exact (Hn E). }
    apply call_inv in Hcall as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn [set_opttemp] in *. cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge m _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
    rewrite (fun_int _ _ dm_mgco _ _ Hsf Hff) in Hcall.
    destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal) as (ty1 & ty2 & w1 & w2 & u1 & u2 & E & -> & E1 & C1 & E2 & C2).
    injection E as <- <-. apply ev_temp in E1. apply ev_temp in E2.
    getnorm E1. rewrite Hm in E1. injection E1 as <-. getnorm E2. injection E2 as <-.
    cbn in C1, C2. injection C1 as <-. injection C2 as <-.
    destruct (mgco_ok m t _ _ _ HI Hcall) as (-> & [(-> & Hnh) | (k & Hk & -> & Lk)]).
    { (* NULL: c's bit names a collided object of type t, so the search finds one *)
      exfalso.
      destruct (Hcit _ _ Nt (sub_bits _ _ _ Hsub Hct)) as (k & Hk & Lk0).
      apply (Hnh k Hk).
      apply (inv_slot m Mint32 k 304 _ HI ltac:(lia) ltac:(cbv [size_chunk]; unfold SLOT; lia)); [ | exact Lk0 ].
      intros j Hj. right. left. split; [ exact Hk | cbv [size_chunk] in Hj; lia ]. }
    apply set_inv in Hso as (vo & Evo & -> & -> & _). apply ev_temp in Evo. getnorm Evo. injection Evo as <-.
    (* m->collidedObjInteractTypes &= ~interactType *)
    apply seq_inv in H as [(t11 & le11 & m11 & t12 & Hd & H) | (Hd & Hn)].
    2: { exfalso. apply seq_inv in Hd as [(? & ? & ? & ? & Hd1 & Hd2) | (Hd1 & Hn1)].
         - apply assign_inv in Hd2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E).
         - exact (Hn1 (set_normal _ _ _ _ _ _ _ _ Hd1)). }
    apply seq_inv in Hd as [(t13 & le13 & m13 & t14 & Hd1 & Hd2) | (Hd1 & Hn)];
      [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ Hd1)) ].
    apply set_inv in Hd1 as (v17 & Ev17 & -> & -> & _).
    get_le Ev17 INT._m (Vptr bm Ptrofs.zero) Hm7.
    pose proof (ev_mf m _ INT._m INT._collidedObjInteractTypes tuint Mint32 164 v17 fo_cit eq_refl ltac:(lia) Hm7 Ev17) as L17.
    rewrite Lc in L17. injection L17 as <-.
    apply assign_inv in Hd2 as (b2 & o2 & bf2 & w & v & Hl & Ea & Ca & As & -> & _).
    destruct (lv_fld ge empty_env m _ INT._m INT._MarioState INT._collidedObjInteractTypes tuint b2 o2 bf2 164 fo_cit Hl)
      as (o0 & Hm' & -> & ->).
    getnorm Hm'. rewrite Hm in Hm'. injection Hm' as <- <-.
    apply (store_by_value ge tuint _ _ _ _ _ _ Mint32) in As; [ | reflexivity | reflexivity ].
    rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia).
    apply ev_binop in Ea as (z1 & z2 & Z1 & Z2 & Zs). apply ev_temp in Z1. getnorm Z1. injection Z1 as <-.
    apply ev_unop in Z2 as (z3 & Z3 & Zu). apply ev_temp in Z3. getnorm Z3. injection Z3 as <-.
    cbn in Zu. injection Zu as <-. cbn in Zs. injection Zs as <-. cbn in Ca. injection Ca as <-.
    rename m11 into m'.
    assert (HI2 : Inv m').
    { apply (inv_store m Mint32 bm 164 _ m' HI As); [ | right; right; lia ].
      intros j Hj. left. split; [ reflexivity | unfold bm_prot; cbv [size_chunk] in Hj; lia ]. }
    assert (HC2 : cit_ok m').
    { exists (Int.and c (Int.not t)). split; [ | exact (sub_clear _ _ _ Hsub) ].
      rewrite (Mem.load_store_same _ _ _ _ _ _ As). reflexivity. }
    assert (Lk' : Mem.load Mint32 m' pb (k * SLOT + 304) = Some (Vint t)).
    { rewrite (Mem.load_store_other _ _ _ _ _ _ As); [ exact Lk | left; exact (not_eq_sym bm_pb) ]. }
    (* t'15 = object->oInteractStatus; the handler runs unless INTERACTED *)
    apply seq_inv in H as [(t15 & le15 & m15 & t16 & He & H) | (He & Hn)];
      [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ He)) ].
    apply set_inv in He as (v15 & _ & -> & -> & _).
    apply if_inv in H as (vc3 & bc3 & _ & _ & H).
    destruct bc3.
    2: { apply skip_inv in H as (-> & -> & ->). split; [ exact HI2 | split; [ exact HC2 | ] ].
         split; [ le_simp; exact Hm | left ].
         split; [ reflexivity | exists i; split; [ le_simp; exact Hi | lia ] ]. }
    apply seq_inv in H as [(t17 & le17 & m17 & t18 & Hf & H) | (Hf & Hn)].
    2: { exfalso. apply seq_inv in Hf as [(? & ? & ? & ? & Hf1 & Hf2) | (Hf1 & Hn1)].
         - apply call_inv in Hf2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E).
         - exact (Hn1 (set_normal _ _ _ _ _ _ _ _ Hf1)). }
    apply seq_inv in Hf as [(t19 & le19 & m19 & t20 & Hf1 & Hf2) | (Hf1 & Hn)];
      [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ Hf1)) ].
    apply set_inv in Hf1 as (vh & Evh & -> & -> & _).
    get_le Evh INT._i (Vint i) Hi'.
    destruct (ev_tab m' _ i INT._handler
                (tptr (Tfunction ((tptr (Tstruct INT._MarioState noattr)) :: tuint ::
                                  (tptr (Tstruct INT._Object noattr)) :: nil) tuint cc_default))
                4 vh fo_hnd eq_refl Hi' Evh) as (tb' & Htb' & Lh).
    rewrite Htb in Htb'. injection Htb' as <-.
    rewrite u_tab in Lh by lia.
    destruct (tab_hnd m' tb i vh HI2 Htb ltac:(lia) Lh) as (h & o & hb & Nh & Hhb & ->).
    (* the handler is a live one *)
    destruct (Htypes k Hk) as (ty & Lty & Hwm).
    assert (Lty' : Mem.load Mint32 m pb (k * SLOT + 304) = Some (Vint ty)).
    { apply (inv_slot m Mint32 k 304 _ HI ltac:(lia) ltac:(cbv [size_chunk]; unfold SLOT; lia)); [ | exact Lty ].
      intros j Hj. right. left. split; [ exact Hk | cbv [size_chunk] in Hj; lia ]. }
    rewrite Lk in Lty'. injection Lty' as <-.
    destruct (pair_live _ _ _ _ Nt Nh Hwm) as (Hlive & ->).
    apply call_inv in Hf2 as (tya' & tyr' & cc' & vf' & vargs' & fd' & vres' & Hcf' & Evf' & Eal' & Hff' & _ & Hcall' & -> & _).
    cbn [set_opttemp] in *. cbn in Hcf'. injection Hcf' as <- <- <-.
    apply ev_temp in Evf'. rewrite PTree.gss in Evf'. injection Evf' as <-.
    destruct (CollWalk.exl3 _ _ _ _ _ _ _ _ _ Eal')
      as (ty1 & ty2 & ty3 & w1 & w2 & w3 & u1 & u2 & u3 & E & -> & E1 & C1 & E2 & C2 & E3 & C3).
    injection E as <- <- <-. apply ev_temp in E1. apply ev_temp in E2. apply ev_temp in E3.
    getnorm E1. rewrite Hm in E1. injection E1 as <-. getnorm E2. injection E2 as <-. getnorm E3. injection E3 as <-.
    cbn in C1, C2, C3. injection C1 as <-. injection C2 as <-. injection C3 as <-.
    destruct (live_call m' k t h hb fd' _ _ _ Hlive Hhb Hff' HI2 Hk Lk' Hcall') as (HI3 & Hcit3).
    assert (HC3 : cit_ok m17) by (destruct HC2 as (c' & Lc' & Hs'); exists c'; split; [ rewrite Hcit3; exact Lc' | exact Hs' ]).
    apply if_inv in H as (vc4 & bc4 & _ & _ & H). destruct bc4.
    - apply brk_inv in H as (-> & -> & ->). split; [ exact HI3 | split; [ exact HC3 | ] ].
      split; [ le_simp; exact Hm | right; reflexivity ].
    - apply skip_inv in H as (-> & -> & ->). split; [ exact HI3 | split; [ exact HC3 | ] ].
      split; [ le_simp; exact Hm | left ].
      split; [ reflexivity | exists i; split; [ le_simp; exact Hi | lia ] ].
  Qed.

  Lemma mi_incr_ok : forall le m t le' m' out, le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    (exists i, le ! INT._i = Some (Vint i) /\ 0 <= Int.signed i < 31) ->
    exec_stmt function_entry2 ge empty_env le m mi_incr t le' m' out ->
    m' = m /\ out = Out_normal /\ LIm le'.
  Proof.
    intros le m t le' m' out Hm (i & Hi & Hr) H.
    unfold mi_incr, mpi_loop in H. cbn [INT.f_mario_process_interactions fn_body] in H.
    apply set_inv in H as (v & Ev & -> & -> & ->).
    apply ev_binop in Ev as (x1 & x2 & X1 & X2 & Xs).
    apply ev_temp in X1. rewrite Hi in X1. injection X1 as <-. apply ev_const in X2. subst x2.
    cbn in Xs. injection Xs as <-.
    split; [ reflexivity | split; [ reflexivity | ] ].
    split; [ le_simp; exact Hm | ].
    exists (Int.add i (Int.repr 1)). split; [ apply PTree.gss | ].
    rewrite Int.add_signed. rewrite (Int.signed_repr 1) by (cbn; lia).
    rewrite Int.signed_repr by (cbn; lia). lia.
  Qed.

  Lemma mi_loop : forall le m t le' m' out, Inv m -> cit_ok m -> LIm le ->
    exec_stmt function_entry2 ge empty_env le m (Sloop mi_body mi_incr) t le' m' out ->
    Inv m' /\ cit_ok m' /\ le' ! INT._m = Some (Vptr bm Ptrofs.zero) /\ out = Out_normal.
  Proof.
    intros le m t le' m' out HI HC HL H.
    remember (Sloop mi_body mi_incr) as S eqn:ES.
    remember empty_env as e eqn:Ee.
    revert HI HC HL. induction H; intros HI HC HL; try discriminate ES; injection ES as E1 E2; subst.
    - match goal with Hb : exec_stmt _ _ _ _ _ mi_body _ _ _ _, Ho : out_break_or_return _ _ |- _ =>
        destruct (mi_iter _ _ _ _ _ _ HI HC HL Hb) as (HI1 & HC1 & Hm1 & [(-> & _) | ->]); inv Ho end.
      auto.
    - match goal with Hb : exec_stmt _ _ _ _ _ mi_incr _ _ _ _, Ho : out_break_or_return _ _ |- _ =>
        unfold mi_incr, mpi_loop in Hb; cbn [INT.f_mario_process_interactions fn_body] in Hb;
        apply set_inv in Hb as (_ & _ & _ & _ & ->); inv Ho end.
    - match goal with Hb : exec_stmt _ _ _ _ _ mi_body _ _ _ _, Hnc : out_normal_or_continue _,
                      Hc : exec_stmt _ _ _ _ _ mi_incr _ _ _ _ |- _ =>
        destruct (mi_iter _ _ _ _ _ _ HI HC HL Hb) as (HI1 & HC1 & Hm1 & [(_ & Hi1) | ->]); [ | inv Hnc ];
        destruct (mi_incr_ok _ _ _ _ _ _ Hm1 Hi1 Hc) as (-> & _ & HL2)
      end.
      eapply IHexec_stmt3; eauto.
  Qed.

  Lemma cit_keep : forall m m', cit_ok m -> Mem.load Mint32 m' bm 164 = Mem.load Mint32 m bm 164 -> cit_ok m'.
  Proof. intros m m' (c & L & Hs) E. exists c. rewrite E. auto. Qed.

  Hypothesis Hckpw : forall m t m' vr, Inv m ->
    eval_funcall function_entry2 ge m (Internal INT.f_check_kick_or_punch_wall) [Vptr bm Ptrofs.zero] t m' vr ->
    Inv m'.

  (* THE LEMMA *)
  Theorem mpi_foot : forall t m' vr,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    Inv m'.
  Proof.
    intros t m' vr H.
    destruct (fentry_r _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & _).
    cbn [fn_params INT.f_mario_process_interactions bind_parameter_temps] in Hb. injection Hb as <-.
    cbn [INT.f_mario_process_interactions fn_body] in Hx.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Hm0 : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by apply PTree.gss; generalize dependent L end.
    intros le0 Hx Hm0.
    (* sDelayInvincTimer = 0; sInvulnerable = ... *)
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & Hx) | (H1 & Hn)].
    2: { exfalso. assert (S1 : SS (Sassign (Evar INT._sDelayInvincTimer tuchar) (Econst_int (Int.repr 0) tint))) by ssp.
         destruct (simp_ok _ _ _ _ _ _ _ H1 S1 Inv_refl Hm0) as (_ & _ & E & _). exact (Hn E). }
    destruct (simp_ok _ _ _ _ _ _ _ H1 ltac:(ssp) Inv_refl Hm0) as (HI1 & Hm1 & _ & L1 & _).
    apply seq_inv in Hx as [(t3 & le3 & m3 & t4 & H2 & Hx) | (H2 & Hn)].
    2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ H2 ltac:(ssp) HI1 Hm1) as (_ & _ & E & _). exact (Hn E). }
    destruct (simp_ok _ _ _ _ _ _ _ H2 ltac:(ssp) HI1 Hm1) as (HI2 & Hm2 & _ & L2 & _).
    assert (HC2 : cit_ok m3) by (apply (cit_keep m0); [ exact cit_ok0 | rewrite L2, L1; reflexivity ]).
    (* the loop, guarded *)
    assert (P3 : forall t5 le5 m5 out5, exec_stmt function_entry2 ge empty_env le3 m3
                   (match fn_body INT.f_mario_process_interactions with
                    | Ssequence _ (Ssequence _ (Ssequence p _)) => p | _ => Sskip end) t5 le5 m5 out5 ->
                   Inv m5 /\ le5 ! INT._m = Some (Vptr bm Ptrofs.zero) /\ out5 = Out_normal).
    { intros t5 le5 m5 out5 H3. cbn [INT.f_mario_process_interactions fn_body] in H3.
      apply seq_inv in H3 as [(t7 & le7 & m7 & t8 & A3 & IF) | (A3 & Hn)].
      2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ A3 ltac:(ssp) HI2 Hm2) as (_ & _ & E & _). exact (Hn E). }
      destruct (simp_ok _ _ _ _ _ _ _ A3 ltac:(ssp) HI2 Hm2) as (HI7 & Hm7 & _ & L7 & _).
      apply if_inv in IF as (vc & bc & _ & _ & IF). destruct bc.
      - apply seq_inv in IF as [(t9 & le9 & m9 & t10 & S0 & Lp) | (S0 & Hn)];
          [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ S0)) ].
        apply set_inv in S0 as (v0 & Ev0 & -> & -> & _). apply ev_const in Ev0. subst v0.
        assert (HL : LIm (PTree.set INT._i (Vint (Int.repr 0)) le7)).
        { split; [ le_simp; exact Hm7 | exists (Int.repr 0); split; [ apply PTree.gss | ] ].
          change (Int.signed (Int.repr 0)) with 0. lia. }
        destruct (mi_loop _ _ _ _ _ _ HI7 (cit_keep _ _ HC2 L7) HL Lp) as (HI9 & _ & Hm9 & ->). auto.
      - apply skip_inv in IF as (-> & -> & ->). auto. }
    apply seq_inv in Hx as [(t5 & le5 & m5 & t6 & H3 & Hx) | (H3 & Hn)].
    2: { exfalso. destruct (P3 _ _ _ _ H3) as (_ & _ & E). exact (Hn E). }
    destruct (P3 _ _ _ _ H3) as (HI5 & Hm5 & _).
    (* the invincibility timer *)
    apply seq_inv in Hx as [(t9 & le9 & m9 & t10 & Q1 & Hx) | (Q1 & Hn)].
    2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ Q1 ltac:(ssp) HI5 Hm5) as (_ & _ & E & _). exact (Hn E). }
    destruct (simp_ok _ _ _ _ _ _ _ Q1 ltac:(ssp) HI5 Hm5) as (HI9 & Hm9 & _ & _).
    (* check_kick_or_punch_wall(m) *)
    apply seq_inv in Hx as [(t11 & le11 & m11 & t12 & Q2 & Hx) | (Q2 & Hn)].
    2: { exfalso. apply call_inv in Q2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E). }
    apply call_inv in Q2 as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn [set_opttemp] in *. cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge _ _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
    rewrite (fun_int _ _ dm_ckpw _ _ Hsf Hff) in Hcall.
    destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal) as (ty1 & w1 & u1 & E & -> & E1 & C1).
    injection E as <-. apply ev_temp in E1. rewrite Hm9 in E1. injection E1 as <-. cbn in C1. injection C1 as <-.
    pose proof (Hckpw _ _ _ _ HI9 Hcall) as HI11.
    (* flags, door text, teleport flag *)
    destruct (simp_ok _ _ _ _ _ _ _ Hx ltac:(ssp) HI11 Hm9) as (HI & _). exact HI.
  Qed.

  (* ---- what the footprint says ---- *)
  (* a slot neither Mario's nor collided is unchanged, byte for byte: in
     particular its oInteractStatus (308) gets no INTERACTED bit *)
  Corollary mpi_other_slot : forall t m' vr k ch d v,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    k <> km -> ~ coll_at k -> 0 <= d -> d + size_chunk ch <= SLOT ->
    Mem.load ch m0 pb (k * SLOT + d) = Some v -> Mem.load ch m' pb (k * SLOT + d) = Some v.
  Proof.
    intros t m' vr k ch d v H Nk Nc Hd Hs L.
    apply (inv_load m' _ _ _ _ (mpi_foot _ _ _ H) Plt_pb); [ | exact L ].
    intros i Hi. replace i with (k * SLOT + (i - k * SLOT)) by lia.
    apply nfp_other; [ lia | exact Nk | exact Nc ].
  Qed.

  (* no slot changes its script cells: nothing is spawned or re-behaviored *)
  Corollary mpi_script : forall t m' vr k d v,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    (d = 460 \/ d = 524) ->
    Mem.load Mint32 m0 pb (k * SLOT + d) = Some v -> Mem.load Mint32 m' pb (k * SLOT + d) = Some v.
  Proof.
    intros t m' vr k d v H Hd L.
    apply (inv_slot m' Mint32 k d _ (mpi_foot _ _ _ H)); [ lia | cbv [size_chunk]; unfold SLOT; lia | | exact L ].
    intros j Hj. cbv [size_chunk] in Hj. right. right. lia.
  Qed.

  (* the kept globals other than the pool and Mario's state are unchanged *)
  Corollary mpi_kept_glob : forall t m' vr id b ch ofs v,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    In id mpi_kept -> Genv.find_symbol ge id = Some b -> b <> bm -> b <> pb ->
    Mem.load ch m0 b ofs = Some v -> Mem.load ch m' b ofs = Some v.
  Proof.
    intros t m' vr id b ch ofs v H Hin Hs N1 N2 L.
    apply (inv_load m' _ _ _ _ (mpi_foot _ _ _ H) (sym_valid _ _ Hs)); [ | exact L ].
    intros i _. exact (nfp_kept _ _ _ Hin Hs N1 N2).
  Qed.

  (* Mario's action: the one he had, or one the live handlers set (no star dance) *)
  Corollary mpi_action : forall t m' vr a,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    Mem.load Mint32 m' bm 12 = Some (Vint a) ->
    Mem.load Mint32 m0 bm 12 = Some (Vint a) \/ In (Int.unsigned a) R_noA_list.
  Proof.
    intros t m' vr a H L. destruct (proj2 (mpi_foot _ _ _ H) a L) as [E | E]; [ left; exact E | ].
    right. exact (mpi_acts_noA _ E).
  Qed.
End IF.
