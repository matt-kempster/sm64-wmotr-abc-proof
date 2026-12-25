(* ======================================================================= *)
(* FlgKeep.v -- UNWIRED: steps that keep ObjFlags.FLG (for PostKeep's       *)
(* ghost fact X0 /\ FLG).                                                   *)
(*   flg_fld    a script command's field store at the running slot: only    *)
(*              OR_INT writes field 1 of a pinned script, its mask off msk; *)
(*   flg_other_slot  any step that keeps the rings, the commands and field  *)
(*              1 of every slot but some generic one;                       *)
(*   flg_spawn  a step that lists one new slot with field 1 = 0.            *)
(* NOT here: the special natives (13 of the 16 sites touch other slots).    *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Clight Memory Globalenvs.
From SM64.Generated Require object_list_processor.
From SM64.Proofs Require Import RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep ObjFamily BhvKeep GsfrKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require ObjFlags PostKeep.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module OF := ObjFlags.
Module PO := PostKeep.

(* the converse of PostKeep.sp_fam *)
Lemma sp_fam' : forall s0 st, ObjFamily.Qfam s0 st -> existsb (Pos.eqb s0) BhvStep.sp_scripts = true ->
  existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = true.
Proof.
  intros s0 st HQ H. apply PO.ex_in in H. pose proof (proj1 (forallb_forall _ _) PO.sp_split _ H) as E. cbv beta in E.
  apply orb_prop in E as [E | E].
  - apply Pos.eqb_eq in E. rewrite (proj2 (ObjFamily.Qfam_tab s0 st OW.REDS PO.reds_tab HQ) E). exact (proj1 BhvKeep.red_mario_sp).
  - apply PO.ex_in in E. pose proof (proj2 (ObjFamily.Qfam_sp s0 st HQ) E) as E0.
    exact (proj1 (forallb_forall _ _) GsfrKeep.sp_sub _ E0).
Qed.

(* the OR_INT constants, as the handler computes them *)
Lemma or_mask_ok : forallb (fun st => implb (existsb (Pos.eqb (v_s st)) OF.flg_ids && existsb (Z.eqb 1) (fields_of st))
  (Int.eq (Int.and (BhvStep.u16_of (w0 st)) (OF.msk (v_s st))) Int.zero)) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mario_id : OW.MARIOS = ObjFamily.MARIO.
Proof. reflexivity. Qed.

(* the running script's constant is off the mask of the slot's own script *)
Lemma or_mask : forall s0 st, In st vm_tab -> In s0 OF.flg_ids -> ObjFamily.Qfam s0 st -> In 1 (fields_of st) ->
  opc st = 17 /\ Int.and (BhvStep.u16_of (w0 st)) (OF.msk s0) = Int.zero.
Proof.
  intros s0 st Hst Hs HQ Hf.
  pose proof (sp_fam' s0 st HQ (proj1 (forallb_forall _ _) PO.flg_sp' s0 Hs)) as Hsp.
  pose proof (proj1 (forallb_forall _ _) OF.flg_sp _ (proj1 (PO.ex_in _ _) Hsp)) as Hfl. cbv beta in Hfl.
  split; [ exact (proj1 (OF.flg_words st Hst (proj1 (PO.ex_in _ _) Hfl) Hf)) | ].
  pose proof (proj1 (forallb_forall _ _) or_mask_ok st Hst) as K. cbv beta in K.
  assert (E1 : existsb (Z.eqb 1) (fields_of st) = true) by (apply existsb_exists; exists 1; split; [ exact Hf | reflexivity ]).
  rewrite Hfl, E1 in K. cbn [andb implb] in K. apply Int.same_if_eq in K.
  unfold OF.msk at 1. destruct (Pos.eqb s0 OW.MARIOS) eqn:E.
  - apply Pos.eqb_eq in E. rewrite mario_id in E. rewrite (proj2 (proj2 HQ) E), <- mario_id in K.
    unfold OF.msk in K. rewrite Pos.eqb_refl in K. exact K.
  - exact (OF.msk_moves _ _ K).
Qed.

(* a script command's store of a field of the running slot *)
Theorem flg_fld : forall lp pool g g1 k0 st0 st ch v f,
  Genv.find_symbol (lp_ge lp) OLP._gObjectPool = Some pool ->
  BhvStep.Vo lp pool (k0 * OW.OSZ) g st0 -> In st vm_tab -> ObjFamily.Qfam (v_s st0) st -> In f (fields_of st) ->
  size_chunk ch = 4 -> Mem.store ch g pool (k0 * OW.OSZ + (136 + 4 * f)) v = Some g1 ->
  (opc st = 17 -> ch = Mint32 /\ exists old, Mem.load Mint32 g pool (k0 * OW.OSZ + (136 + 4 * f)) = Some (Vint old)
     /\ v = Vint (Int.or old (BhvStep.u16_of (w0 st)))) ->
  OF.flg_at (lp_ge lp) pool g k0 -> OF.FLG (lp_ge lp) g -> OF.FLG (lp_ge lp) g1.
Proof.
  intros lp pool g g1 k0 st0 st ch v f Hpool HV Hst HQ Hf Sz S Hor F0.
  pose proof (proj1 (forallb_forall _ _) vm_fields_in_rawdata st Hst) as B. cbv beta in B.
  pose proof (proj1 (forallb_forall _ _) B f Hf) as B1. cbv beta in B1. clear B.
  apply andb_prop in B1 as [B1 B2]. apply Z.leb_le in B1. apply Z.ltb_lt in B2.
  assert (LD : forall j off, 0 <= off -> off + 4 <= OW.OSZ -> j <> k0 \/ off + 4 <= 136 + 4 * f \/ 136 + 4 * f + 4 <= off ->
            Mem.load Mint32 g1 pool (j * OW.OSZ + off) = Mem.load Mint32 g pool (j * OW.OSZ + off)).
  { intros j off O1 O2 N. eapply Mem.load_store_other; [ exact S | right ]. rewrite Sz. cbn [size_chunk].
    clear - B1 B2 O1 O2 N. unfold OW.OSZ in *. lia. }
  assert (Cmd : forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)).
  { intros j. rewrite !BhvKeep.ld32_load. clear - LD B1 B2. apply LD; unfold OW.O_CMD, OW.OSZ; lia. }
  refine (PO.flg_tr_g (lp_ge lp) pool Hpool g g1 _ Cmd _).
  - intros la Sl. apply BhvKeep.rings_link.
    + intros j _. rewrite !BhvKeep.ld32_load. clear - LD B1 B2. split; apply LD; unfold OW.O_PREV, OW.O_NEXT, OW.OSZ; lia.
    + intros z. rewrite !BhvKeep.ld32_load. eapply Mem.load_store_other; [ exact S | left ].
      intros ->. pose proof (Genv.genv_vars_inj _ _ _ Hpool Sl) as E. vm_compute in E. discriminate E.
  - intros j Hj. unfold OF.O_OFLAGS. destruct (Z.eq_dec j k0) as [-> | N]; [ | right; clear - LD N; apply LD; unfold OW.OSZ; lia ].
    destruct (Z.eq_dec f 1) as [-> | N1]; [ left | right; clear - LD N1; apply LD; unfold OW.OSZ; lia ].
    intros s Hs R. rewrite (PO.runs_eq (lp_ge lp) pool g g1 k0 s (Cmd k0)) in R.
    pose proof (proj1 (PO.runs_vo lp pool k0 g st0 s HV) R) as Es. rewrite Es in HQ.
    destruct (or_mask s st Hst Hs HQ Hf) as (Op & M). destruct (Hor Op) as (-> & old & Lo & ->).
    destruct (F0 s Hs R) as (f0 & L0 & A0). unfold OF.O_OFLAGS in L0. change (136 + 4 * 1) with 140 in *.
    rewrite Lo in L0. injection L0 as <-.
    exists (Int.or old (BhvStep.u16_of (w0 st))). split; [ exact (Mem.load_store_same _ _ _ _ _ _ S) | exact (OF.flg_or _ _ _ A0 M) ].
Qed.

(* a step that keeps the rings, the commands and field 1 of every slot but
   one running none of the scripts *)
Lemma flg_other_slot : forall (ge : genv) pool k0, Genv.find_symbol ge OLP._gObjectPool = Some pool -> forall g g1,
  (forall la, Genv.find_symbol ge OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
  (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
  (forall s, In s OF.flg_ids -> OW.runs ge pool g k0 s = false) ->
  (forall j, j <> k0 -> Mem.load Mint32 g1 pool (j * OW.OSZ + OF.O_OFLAGS) = Mem.load Mint32 g pool (j * OW.OSZ + OF.O_OFLAGS)) ->
  OF.FLG ge g -> OF.FLG ge g1.
Proof.
  intros ge pool k0 Hpool g g1 R C N L. apply (PO.flg_tr_g ge pool Hpool g g1 R C). intros j _.
  destruct (Z.eq_dec j k0) as [-> | Nj]; [ left | right; exact (L j Nj) ].
  apply OF.flg_other. intros s Hs. rewrite (PO.runs_eq ge pool g g1 k0 s (C k0)). exact (N s Hs).
Qed.

(* one new listed slot jn, its field 1 zero (allocate_object) *)
Lemma flg_spawn : forall (ge : genv) g g1,
  (forall pool la rs', Genv.find_symbol ge OLP._gObjectPool = Some pool -> Genv.find_symbol ge OLP._gObjectListArray = Some la ->
     OW.rings g1 pool la = Some rs' -> exists rs jn, OW.rings g pool la = Some rs
       /\ Mem.load Mint32 g1 pool (jn * OW.OSZ + OF.O_OFLAGS) = Some (Vint Int.zero)
       /\ forall k, In k (concat rs') -> k <> jn -> In k (concat rs)
          /\ OW.ld32 g1 pool (k * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (k * OW.OSZ + OW.O_CMD)
          /\ Mem.load Mint32 g1 pool (k * OW.OSZ + OF.O_OFLAGS) = Mem.load Mint32 g pool (k * OW.OSZ + OF.O_OFLAGS)) ->
  OF.FLG ge g -> OF.FLG ge g1.
Proof.
  intros ge g g1 K. apply OF.flg_ext. intros pool la rs' Sp Sl R. destruct (K pool la rs' Sp Sl R) as (rs & jn & R0 & Z0 & H).
  exists rs. split; [ exact R0 | ]. intros k Hk.
  destruct (Z.eq_dec k jn) as [-> | N]; [ left; exact (OF.flg_zero ge pool g1 jn Z0) | right ].
  destruct (H k Hk N) as (Hin & C & L). split; [ exact Hin | split; [ | exact L ] ].
  intros s _ Rs. rewrite <- (PO.runs_eq ge pool g g1 k s C). exact Rs.
Qed.
