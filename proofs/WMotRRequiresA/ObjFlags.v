(* ======================================================================= *)
(* ObjFlags.v -- FLG (ObjWorld.ow_flg): the script commands keep it.        *)
(* (GOAL 2 objects, 2026-12-25.)                                            *)
(*   flg_sp / flg_sp'   ObjWorld.flg_ids = BhvStep.sp_scripts + sink_ids    *)
(*   sp_fam, flg_fam'   a script family is special (has a mask) as a whole   *)
(*   f1_ok      the script commands: the only one of flg_ids' reachable     *)
(*              words writing field 1 (oFlags) is OR_INT, its mask off msk   *)
(*   f1_keep    a script command's store of field 1 at the running slot      *)
(*   flg_st     a store of any other field (or of field 1, given its keep)   *)
(*   flg_or / flg_clear   what OR and AND keep                              *)
(* Used by ObjStep (the script rows) and PostKeep (BhvStep.post_keep, which  *)
(* was FALSE without the clause: cur_obj_update's tail moves oPos when       *)
(* oFlags has a bit of 0xA06, and nothing said a pinned slot had none).      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight Memory Globalenvs.
From SM64.Generated Require object_list_processor behavior_data.
From SM64.Proofs Require Import RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep ObjFamily ObjVmSwap BhvKeep GsfrKeep.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.

Lemma moves_bits : 2566 = Z.shiftl 1 1 + Z.shiftl 1 2 + Z.shiftl 1 9 + Z.shiftl 1 11.
Proof. reflexivity. Qed.
Lemma msk_or : forall s, OW.msk s = OW.MOVES \/ OW.msk s = OW.MOVES0.
Proof. intros s. unfold OW.msk. destruct (Pos.eqb s OW.MARIOS); auto. Qed.
(* a flag word with the script's mask clear has MOVES clear *)
Lemma msk_moves : forall s f, Int.and f (OW.msk s) = Int.zero -> Int.and f OW.MOVES = Int.zero.
Proof.
  intros s f H. destruct (msk_or s) as [E | E]; rewrite E in H; [ exact H | ].
  change OW.MOVES with (Int.and OW.MOVES0 OW.MOVES). rewrite <- Int.and_assoc, H. apply Int.and_zero_l.
Qed.
Lemma flg_or : forall k f c, Int.and f k = Int.zero -> Int.and c k = Int.zero ->
  Int.and (Int.or f c) k = Int.zero.
Proof. intros k f c A B. rewrite Int.and_or_distrib_l, A, B. reflexivity. Qed.
Lemma flg_clear : forall k f c, Int.and f k = Int.zero -> Int.and (Int.and f c) k = Int.zero.
Proof.
  intros k f c A. rewrite Int.and_assoc, (Int.and_commut c k), <- Int.and_assoc, A. apply Int.and_zero_l.
Qed.

(* ---- the script lists ---- *)
Lemma flg_sp : forallb (fun s => existsb (Pos.eqb s) OW.flg_ids) BhvStep.sp_scripts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma flg_sp' : forallb (fun s => existsb (Pos.eqb s) BhvStep.sp_scripts || existsb (Pos.eqb s) OW.sink_ids) OW.flg_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma sp_split : forallb (fun s => Pos.eqb s OW.REDS || existsb (Pos.eqb s) OW.sp_scripts) BhvStep.sp_scripts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ex_in : forall s l, existsb (Pos.eqb s) l = true <-> In s l.
Proof.
  intros s l. rewrite existsb_exists. split.
  - intros (x & Hx & E). apply Pos.eqb_eq in E. subst x. exact Hx.
  - intros H. exists s. split; [ exact H | apply Pos.eqb_refl ].
Qed.
Lemma reds_tab : In OW.REDS OW.tab_scripts.
Proof. apply ex_in. vm_compute. reflexivity. Qed.
(* special is a property of the family *)
Lemma sp_fam : forall s0 st, ObjFamily.Qfam s0 st -> existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = true ->
  existsb (Pos.eqb s0) BhvStep.sp_scripts = true.
Proof.
  intros s0 st HQ H. apply ex_in in H. pose proof (proj1 (forallb_forall _ _) sp_split _ H) as E. cbv beta in E.
  apply orb_prop in E as [E | E].
  - apply Pos.eqb_eq in E. rewrite (proj1 (ObjFamily.Qfam_tab s0 st OW.REDS reds_tab HQ) E).
    exact (proj1 BhvKeep.red_mario_sp).
  - apply ex_in in E. pose proof (proj1 (ObjFamily.Qfam_sp s0 st HQ) E) as E0.
    exact (proj1 (forallb_forall _ _) GsfrKeep.sp_sub s0 E0).
Qed.
Lemma sp_fam' : forall s0 st, ObjFamily.Qfam s0 st -> existsb (Pos.eqb s0) BhvStep.sp_scripts = true ->
  existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = true.
Proof.
  intros s0 st HQ H. apply ex_in in H. pose proof (proj1 (forallb_forall _ _) sp_split _ H) as E. cbv beta in E.
  apply orb_prop in E as [E | E].
  - apply Pos.eqb_eq in E. rewrite (proj2 (ObjFamily.Qfam_tab s0 st OW.REDS reds_tab HQ) E). exact (proj1 BhvKeep.red_mario_sp).
  - apply ex_in in E. pose proof (proj2 (ObjFamily.Qfam_sp s0 st HQ) E) as E0.
    exact (proj1 (forallb_forall _ _) GsfrKeep.sp_sub _ E0).
Qed.
Lemma flg_fam' : forall s0 st, ObjFamily.Qfam s0 st -> In s0 OW.flg_ids ->
  In (v_s st) OW.flg_ids /\ OW.msk s0 = OW.msk (v_s st).
Proof.
  intros s0 st HQ H.
  assert (H' : In (v_s st) OW.flg_ids).
  { pose proof (proj1 (forallb_forall _ _) flg_sp' s0 H) as E0. cbv beta in E0.
    apply orb_prop in E0 as [E0 | E0]; [ | destruct (ObjFamily.Qfam_ns0 _ _ HQ (proj1 (ex_in _ _) E0)) ].
    pose proof (sp_fam' s0 st HQ E0) as E. apply ex_in in E.
    exact (proj1 (ex_in _ _) (proj1 (forallb_forall _ _) flg_sp _ E)). }
  split; [ exact H' | exact (proj2 (ObjVmSwap.flg_fam s0 st HQ H')) ].
Qed.

(* ---- which script a slot runs ---- *)
Lemma runs_eq : forall (ge : genv) pool m m1 k s, OW.ld32 m1 pool (k * OW.OSZ + OW.O_CMD) = OW.ld32 m pool (k * OW.OSZ + OW.O_CMD) ->
  OW.runs ge pool m1 k s = OW.runs ge pool m k s.
Proof. intros ge pool m m1 k s E. unfold OW.runs. rewrite E. reflexivity. Qed.
Lemma runs_vo : forall lp pool k m st s, BhvStep.Vo lp pool (k * OW.OSZ) m st ->
  (OW.runs (lp_ge lp) pool m k s = true <-> v_s st = s).
Proof.
  intros lp pool k m st s ((b & Hb & L) & _). unfold OW.runs, OW.ld32. rewrite CM.load_eq, L. unfold OW.sym_is. split.
  - intros R. destruct (Genv.find_symbol (lp_ge lp) s) as [b' |] eqn:Hs; [ | discriminate R ].
    apply Pos.eqb_eq in R. subst b'. exact (Genv.genv_vars_inj _ _ _ Hb Hs).
  - intros <-. rewrite Hb. apply Pos.eqb_refl.
Qed.

(* ---- a store of one field ---- *)
Lemma runs_st : forall (ge : genv) pool m m1 ch js f v s, Mem.store ch m pool (js * OW.OSZ + 136 + 4 * f) v = Some m1 ->
  size_chunk ch <= 4 -> 0 <= f <= 80 -> forall k, OW.runs ge pool m1 k s = OW.runs ge pool m k s.
Proof.
  intros ge pool m m1 ch js f v s S Hc Hf k. apply runs_eq. unfold OW.ld32. rewrite !CM.load_eq.
  apply (Mem.load_store_other _ _ _ _ _ _ S). right. pose proof (size_chunk_pos ch).
  unfold OW.OSZ, OW.O_CMD in *. cbn [size_chunk]. lia.
Qed.
Lemma flg_st : forall (ge : genv) pool m m1 ch js f v, Mem.store ch m pool (js * OW.OSZ + 136 + 4 * f) v = Some m1 ->
  size_chunk ch <= 4 -> 0 <= f <= 80 -> (f = 1 -> OW.flg_at ge pool m js -> OW.flg_at ge pool m1 js) ->
  (f = 10 \/ f = 23 -> forall s, In s OW.vel_ids -> OW.runs ge pool m js s = false) ->
  forall k, OW.flg_at ge pool m k -> OW.flg_at ge pool m1 k.
Proof.
  intros ge pool m m1 ch js f v S Hc Hf H1 HV k F.
  assert (D : (f = 1 /\ k = js) \/ (f <> 1 \/ k <> js)) by lia. destruct D as [(E1 & ->) | D]; [ exact (H1 E1 F) | ].
  apply (OW.flg_at_ext ge pool m m1 k); [ | | | exact F ].
  - intros s _ R. rewrite (runs_st ge pool m m1 ch js f v s S Hc Hf k) in R. exact R.
  - apply (Mem.load_store_other _ _ _ _ _ _ S). right. pose proof (size_chunk_pos ch).
    unfold OW.OSZ, OW.O_OFLAGS in *. cbn [size_chunk]. lia.
  - intros s Iv Rs. assert (D2 : (f <> 10 /\ f <> 23) \/ k <> js).
    { destruct (Z.eq_dec k js) as [-> | N]; [ left | right; exact N ]. split; intros E; [ rewrite (HV (or_introl E) s Iv) in Rs | rewrite (HV (or_intror E) s Iv) in Rs ]; discriminate Rs. }
    pose proof (size_chunk_pos ch). split; apply (Mem.load_store_other _ _ _ _ _ _ S); right; unfold OW.OSZ in *; cbn [size_chunk]; lia.
Qed.

(* ---- the script commands (vm_tab: every reachable word) ---- *)
Definition F1OPS : list Z := [14; 15; 16; 17; 19; 20; 52].
Lemma f1_ok : forallb (fun st => implb (existsb (Pos.eqb (v_s st)) OW.flg_ids && existsb (Z.eqb (opc st)) F1OPS && (byte2 (w0 st) =? 1))
    ((opc st =? 17) && Int.eq (Int.and (BhvStep.u16_of (w0 st)) (OW.msk (v_s st))) Int.zero)) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma f1_word : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> In (Z.shiftr w 24) F1OPS -> byte2 w = 1 ->
  In (v_s st) OW.flg_ids -> Z.shiftr w 24 = 17 /\ Int.and (BhvStep.u16_of w) (OW.msk (v_s st)) = Int.zero.
Proof.
  intros st w Hst Hw Ho E1 Hs. pose proof (proj1 (forallb_forall _ _) f1_ok st Hst) as A. cbv beta in A.
  unfold opc, w0 in A. rewrite Hw in A. rewrite (proj2 (ex_in _ _) Hs), E1 in A.
  assert (E : existsb (Z.eqb (Z.shiftr w 24)) F1OPS = true)
    by (apply existsb_exists; exists (Z.shiftr w 24); split; [ exact Ho | apply Z.eqb_refl ]).
  rewrite E in A. change (1 =? 1) with true in A. cbn [andb implb] in A. apply andb_prop in A as [A B].
  apply Z.eqb_eq in A. apply Int.same_if_eq in B. exact (conj A B).
Qed.

(* PARENT_BIT_CLEAR never names oVelY or oGravity *)
Lemma p51_ok : forallb (fun st => implb (opc st =? 51) (negb (byte2 (w0 st) =? 10) && negb (byte2 (w0 st) =? 23))) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma p51_word : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 51 -> byte2 w <> 10 /\ byte2 w <> 23.
Proof.
  intros st w Hst Hw Ho. pose proof (proj1 (forallb_forall _ _) p51_ok st Hst) as A. cbv beta in A.
  unfold opc, w0 in A. rewrite Hw, Ho in A. change (51 =? 51) with true in A. cbn [implb] in A. apply andb_prop in A as [A B].
  apply negb_true_iff in A, B. split; apply Z.eqb_neq; assumption.
Qed.
Lemma nvel : forall s0 st, ObjFamily.Qfam s0 st -> ~ In s0 OW.vel_ids.
Proof. intros s0 st HQ I. exact (ObjFamily.Qfam_ns0 _ _ HQ (OW.vel_sink _ I)). Qed.

(* the running slot k (at st0 in the ghost, at st, of st0's family, in the
   script loop) stores its field 1 *)
Theorem f1_keep : forall lp pool m m1 k st0 st w ch v, BhvStep.Vo lp pool (k * OW.OSZ) m st0 -> In st vm_tab ->
  ObjFamily.Qfam (v_s st0) st -> word_at (v_s st) (v_i st) = Some w -> In (Z.shiftr w 24) F1OPS -> byte2 w = 1 ->
  Mem.store ch m pool (k * OW.OSZ + 136 + 4 * byte2 w) v = Some m1 -> size_chunk ch <= 4 ->
  (Z.shiftr w 24 = 17 -> ch = Mint32 /\ exists old, Mem.load Mint32 m pool (k * OW.OSZ + 136 + 4 * byte2 w) = Some (Vint old)
     /\ v = Vint (Int.or old (BhvStep.u16_of w))) ->
  OW.flg_at (lp_ge lp) pool m k -> OW.flg_at (lp_ge lp) pool m1 k.
Proof.
  intros lp pool m m1 k st0 st w ch v HV Hst HQ Hw Ho E1 S Hc H17 F s Hs R.
  rewrite E1 in S, H17. rewrite (runs_st _ pool m m1 ch k 1 v s S Hc ltac:(lia) k) in R.
  pose proof (proj1 (runs_vo lp pool k m st0 s HV) R) as Es. rewrite Es in HQ.
  destruct (flg_fam' s st HQ Hs) as (Hs' & Em).
  destruct (f1_word st w Hst Hw Ho E1 Hs') as (E17 & M). rewrite <- Em in M.
  destruct (H17 E17) as (-> & old & Lo & ->). destruct (F s Hs R) as ((f0 & L0 & A0) & _). unfold OW.O_OFLAGS in *.
  rewrite <- Z.add_assoc in Lo, S. change (136 + 4 * 1) with 140 in Lo, S. rewrite Lo in L0. injection L0 as <-.
  split; [ | intros Iv; exact (False_ind _ (ObjFamily.Qfam_ns0 _ _ HQ (OW.vel_sink _ Iv))) ].
  exists (Int.or old (BhvStep.u16_of w)). split; [ exact (Mem.load_store_same _ _ _ _ _ _ S) | exact (flg_or _ _ _ A0 M) ].
Qed.
(* EOF *)
