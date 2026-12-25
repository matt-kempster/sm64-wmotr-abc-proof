(* ======================================================================= *)
(* ObjFlags.v -- FLG: a slot running a script whose position the objects   *)
(* invariant pins has no moving flag (GOAL 2 objects, 2026-12-25).         *)
(* NOT threaded: the design for BhvStep.post_keep.                         *)
(*                                                                         *)
(* cur_obj_update's tail (BhvStep.COU_POST) moves oPos when oFlags (field  *)
(* 1) has a bit of 0x206: MOVE_XZ_USING_FVEL (1 << 1),                     *)
(* MOVE_Y_WITH_TERMINAL_VEL (1 << 2), TRANSFORM_RELATIVE_TO_PARENT         *)
(* (1 << 9), and stores throwMatrix (PhiW reads it) when it has 0x800,     *)
(* SET_THROW_MATRIX_FROM_TRANSFORM (1 << 11): the mask is 0xA06.  obj_w pins the position of the slots running flg_ids and     *)
(* said nothing of their oFlags, so post_keep was FALSE as stated.         *)
(* Mario's slot also has bit 0 (UPDATE_GFX_POS_AND_ANGLE) clear: with it  *)
(* the tail would write gfx cells PhiW's frame reads (msk).                *)
(*   flg_words    the script commands: the only one of flg_ids' reachable  *)
(*                words writing field 1 is OR_INT, its mask off msk        *)
(*   flg_or / flg_clear   what OR and AND keep                             *)
(*   flg_ext      a step leaving the scripts and field 1 keeps FLG         *)
(*   flg_zero     a fresh slot (oFlags 0, allocate_object)                 *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight Memory Globalenvs.
From SM64.Generated Require object_list_processor behavior_data.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.

Definition O_OFLAGS : Z := 140.              (* rawData[1], oFlags *)
Definition MOVES : int := Int.repr 2566.     (* 0xA06 *)
Lemma moves_bits : 2566 = Z.shiftl 1 1 + Z.shiftl 1 2 + Z.shiftl 1 9 + Z.shiftl 1 11.
Proof. reflexivity. Qed.

Definition MOVES0 : int := Int.repr 2567.    (* 0xA07 *)
Definition msk (s : ident) : int := if Pos.eqb s OW.MARIOS then MOVES0 else MOVES.
Lemma msk_or : forall s, msk s = MOVES \/ msk s = MOVES0.
Proof. intros s. unfold msk. destruct (Pos.eqb s OW.MARIOS); auto. Qed.
(* a flag word with the script's mask clear has MOVES clear *)
Lemma msk_moves : forall s f, Int.and f (msk s) = Int.zero -> Int.and f MOVES = Int.zero.
Proof.
  intros s f H. destruct (msk_or s) as [E | E]; rewrite E in H; [ exact H | ].
  change MOVES with (Int.and MOVES0 MOVES). rewrite <- Int.and_assoc, H. apply Int.and_zero_l.
Qed.

(* every script of BhvStep.sp_scripts (flg_sp): the two boxes too, though no
   obj_w clause reads their position, because a slot Mario USES is only
   known to run a special script (ow_tie) and PhiW reads its oPosY *)
Definition flg_ids : list ident := [OW.REDS; OW.HSTARS; OW.POLES; OW.CANS; OW.LIDS; OW.MARIOS; OW.BOXS;
  SM64.Generated.behavior_data._bhvJumpingBox].
Lemma flg_sp : forallb (fun s => existsb (Pos.eqb s) flg_ids) BhvStep.sp_scripts = true.
Proof. vm_compute. reflexivity. Qed.

Definition flg_at (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  forall s, In s flg_ids -> OW.runs ge pool m k s = true ->
    exists f, Mem.load Mint32 m pool (k * OW.OSZ + O_OFLAGS) = Some (Vint f) /\ Int.and f (msk s) = Int.zero.

Definition FLG (ge : genv) (m : mem) : Prop := forall pool la rs,
  Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
  OW.rings m pool la = Some rs -> forall k, In k (concat rs) -> flg_at ge pool m k.

(* ---- the check, at every pool slot ---- *)
Definition flg_slot_b (ge : genv) (pool : block) (m : mem) (k : Z) : bool :=
  forallb (fun s => negb (OW.runs ge pool m k s)
  || match CM.load Mint32 m pool (k * OW.OSZ + O_OFLAGS) with
     | Some (Vint f) => Int.eq (Int.and f (msk s)) Int.zero
     | _ => false
     end) flg_ids.
Definition flg_b (ge : genv) (pool : block) (m : mem) : bool :=
  forallb (fun k => flg_slot_b ge pool m (Z.of_nat k)) (seq 0 (Z.to_nat OW.NSLOT)).

Lemma flg_b_at : forall (ge : genv) pool m, flg_b ge pool m = true ->
  forall k, 0 <= k < OW.NSLOT -> flg_at ge pool m k.
Proof.
  intros ge pool m H k Hk s Hs R. unfold flg_b in H. rewrite forallb_forall in H.
  assert (Hin : In (Z.to_nat k) (seq 0 (Z.to_nat OW.NSLOT))) by (apply in_seq; unfold OW.NSLOT in *; lia).
  specialize (H _ Hin). cbv beta in H. rewrite Z2Nat.id in H by lia. unfold flg_slot_b in H.
  rewrite forallb_forall in H. specialize (H s Hs). cbv beta in H. rewrite R in H. cbn [negb orb] in H. rewrite CM.load_eq in H.
  destruct (Mem.load Mint32 m pool (k * OW.OSZ + O_OFLAGS)) as [[| f | | | |] |]; try discriminate H.
  exists f. split; [ reflexivity | apply Int.same_if_eq; exact H ].
Qed.

(* ---- the script commands ---- *)

Lemma flg_words_ok : forallb (fun st => implb (existsb (Pos.eqb (v_s st)) flg_ids && existsb (Z.eqb 1) (fields_of st))
    ((opc st =? 17) && (Z.land (w0 st) (Int.unsigned (msk (v_s st))) =? 0))) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma flg_words : forall st, In st vm_tab -> In (v_s st) flg_ids -> In 1 (fields_of st) ->
  opc st = 17 /\ Z.land (w0 st) (Int.unsigned (msk (v_s st))) = 0.
Proof.
  intros st Hst Hs Hf. pose proof (proj1 (forallb_forall _ _) flg_words_ok st Hst) as E. cbv beta in E.
  assert (E1 : existsb (Pos.eqb (v_s st)) flg_ids = true)
    by (apply existsb_exists; exists (v_s st); split; [ exact Hs | apply Pos.eqb_refl ]).
  assert (E2 : existsb (Z.eqb 1) (fields_of st) = true)
    by (apply existsb_exists; exists 1; split; [ exact Hf | reflexivity ]).
  rewrite E1, E2 in E. cbn [andb implb] in E. apply andb_prop in E as [A B].
  apply Z.eqb_eq in A. apply Z.eqb_eq in B. exact (conj A B).
Qed.

Lemma flg_or : forall k f c, Int.and f k = Int.zero -> Int.and c k = Int.zero ->
  Int.and (Int.or f c) k = Int.zero.
Proof. intros k f c A B. rewrite Int.and_or_distrib_l, A, B. reflexivity. Qed.
Lemma flg_clear : forall k f c, Int.and f k = Int.zero -> Int.and (Int.and f c) k = Int.zero.
Proof.
  intros k f c A. rewrite Int.and_assoc, (Int.and_commut c k), <- Int.and_assoc, A. apply Int.and_zero_l.
Qed.

(* ---- keepers ---- *)
(* what a slot's own store does: its script and field 1 given *)
Lemma flg_at_ext : forall (ge : genv) pool m m' k,
  (forall s, In s flg_ids -> OW.runs ge pool m' k s = true -> OW.runs ge pool m k s = true) ->
  Mem.load Mint32 m' pool (k * OW.OSZ + O_OFLAGS) = Mem.load Mint32 m pool (k * OW.OSZ + O_OFLAGS) ->
  flg_at ge pool m k -> flg_at ge pool m' k.
Proof. intros ge pool m m' k R L H s Hs Rs. rewrite L. exact (H s Hs (R s Hs Rs)). Qed.

(* every listed slot after the step was listed before with the same script
   and field 1, or satisfies the clause outright (a spawned child, the
   running slot at an OR_INT) *)
Lemma flg_ext : forall (ge : genv) m m',
  (forall pool la rs', Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
     Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m' pool la = Some rs' ->
     exists rs, OW.rings m pool la = Some rs /\ forall k, In k (concat rs') ->
       flg_at ge pool m' k
       \/ (In k (concat rs)
           /\ (forall s, In s flg_ids -> OW.runs ge pool m' k s = true -> OW.runs ge pool m k s = true)
           /\ Mem.load Mint32 m' pool (k * OW.OSZ + O_OFLAGS) = Mem.load Mint32 m pool (k * OW.OSZ + O_OFLAGS))) ->
  FLG ge m -> FLG ge m'.
Proof.
  intros ge m m' K H pool la rs' Sp Sl R k Hk. destruct (K pool la rs' Sp Sl R) as (rs & Rm & Kk).
  destruct (Kk k Hk) as [D | (Hin & Rs & L)]; [ exact D | ].
  exact (flg_at_ext ge pool m m' k Rs L (H pool la rs Sp Sl Rm k Hin)).
Qed.

(* a slot running none of the scripts, whatever its oFlags *)
Lemma flg_other : forall (ge : genv) pool m k, (forall s, In s flg_ids -> OW.runs ge pool m k s = false) -> flg_at ge pool m k.
Proof. intros ge pool m k N s Hs R. rewrite (N s Hs) in R. discriminate R. Qed.

(* a fresh slot: allocate_object zeroes rawData *)
Lemma flg_zero : forall (ge : genv) pool m k,
  Mem.load Mint32 m pool (k * OW.OSZ + O_OFLAGS) = Some (Vint Int.zero) -> flg_at ge pool m k.
Proof. intros ge pool m k L s _ _. exists Int.zero. split; [ exact L | apply Int.and_zero_l ]. Qed.
