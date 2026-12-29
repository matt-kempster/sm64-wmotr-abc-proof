(* SinkTurn.v -- the whole update of a script whose height obj_w pins (ObjWorld.sink_ids).                                      *)
(* The ghost of ObjInv.INVk would break the pin while the update runs, and ObjFamily.Qfam excludes these scripts.  Here the     *)
(* ghost's slot runs a plain STAND-IN script Sd: the script cells are free in GR, so only the ghost knows.  Every keeper for a  *)
(* plain script then applies.  The pinned cells (y, oFlags, timer) are followed in the real memory by the caller.              *)
(*   pk       the ghost with the slot's command and stack index overwritten                                                    *)
(*   DW       the stage: a ghost with Pobjc whose slot runs Sd                                                                 *)
(*   dw_pre   holds after cur_obj_update's prologue                                                                            *)
(*   dw_hole  kept by a store of a non-pointer outside what PhiW and obj_w read                                                *)
(*   dw_tail  after the tail the REAL memory has Pobjc, given the pins there                                                   *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjStep ObjExit ObjFamily ObjPhase PreKeep PostKeep PostWalk TailRun PollKeep BhvStep ClearKeep StepFree SlotHole ObjAnchor SlotMore FpuFloor NvTab SurfXf EnvSwap ObjFlags.
From SM64.Proofs.WMotRRequiresA Require SinkSwap.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Module SF := SinkSwap.SF.
Notation NoP := (fun _ : block => False).
Notation PH := PreKeep.PreHole.

(* ---- 1. the slot's command and stack index overwritten ---- *)
Section PK.
Variables (lp : Clight.program) (pool bcc : block) (oc : Z) (bC : block).
Hypothesis HbC : BhvStep.scr_b lp bC.
Notation scr := (BhvStep.scr_b lp).
Notation Pfr := (BhvStep.Pfr pool oc bcc).
Definition byt : list memval := encode_val Mint32 (Vptr bC Ptrofs.zero) ++ encode_val Mint32 (Vint Int.zero).
Definition cel (b : block) (o : Z) : Prop := b = pool /\ oc + 460 <= o < oc + 468.
Lemma cel_dec : forall b o, {cel b o} + {~ cel b o}.
Proof.
  intros b o. unfold cel. destruct (peq b pool) as [E | N]; [ | right; intros (E & _); exact (N E) ].
  destruct (Z_lt_le_dec o (oc + 460)); [ right; intros (_ & H); lia | ].
  destruct (Z_lt_le_dec o (oc + 468)); [ left; split; [ exact E | lia ] | right; intros (_ & H); lia ].
Qed.
Lemma byt_ok : forall mv, In mv byt -> BhvStep.pmvok scr mv.
Proof using HbC. intros mv H. cbn in H. repeat (destruct H as [<- | H]; [ first [ exact HbC | exact I ] | ]). destruct H. Qed.
Lemma byt_len : List.length byt = 8%nat. Proof. reflexivity. Qed.

Section ONE.
Variable g : mem.
Definition pk_c : PMap.t (ZMap.t memval) := PMap.set pool (Mem.setN byt (oc + 460) ((Mem.mem_contents g) !! pool)) (Mem.mem_contents g).
Definition pk : mem.
Proof.
  refine (Mem.mkmem pk_c (Mem.mem_access g) (Mem.nextblock g) (Mem.access_max g) (Mem.nextblock_noaccess g) _).
  intros b. unfold pk_c. rewrite PMap.gsspec.
  destruct (peq b pool); [ rewrite Mem.setN_default; apply Mem.contents_default | apply Mem.contents_default ].
Defined.
Lemma pk_perm : forall b o kk p, Mem.perm pk b o kk p <-> Mem.perm g b o kk p.
Proof. intros b o kk p. unfold Mem.perm. cbn. reflexivity. Qed.
Lemma pk_out : forall b o, ~ cel b o -> ZMap.get o ((Mem.mem_contents pk) !! b) = ZMap.get o ((Mem.mem_contents g) !! b).
Proof.
  intros b o N. cbn [Mem.mem_contents pk]. unfold pk_c. rewrite PMap.gsspec. destruct (peq b pool) as [-> | Nb]; [ | reflexivity ].
  rewrite Mem.setN_outside; [ reflexivity | ]. rewrite byt_len. unfold cel in N. lia.
Qed.
Lemma pk_at : forall o, oc + 460 <= o < oc + 468 -> ZMap.get o ((Mem.mem_contents pk) !! pool) = ZMap.get o (Mem.setN byt (oc + 460) (ZMap.init Undef)).
Proof.
  intros o Ho. cbn [Mem.mem_contents pk]. unfold pk_c. rewrite PMap.gss.
  assert (E : o = oc + 460 + Z.of_nat (Z.to_nat (o - (oc + 460)))) by lia. assert (L : (Z.to_nat (o - (oc + 460)) < 8)%nat) by lia.
  rewrite E. generalize dependent (Z.to_nat (o - (oc + 460))). intros n _ L. generalize (oc + 460). intros p. unfold byt.
  assert (K : forall (l : list memval) c c' q j, (j < List.length l)%nat -> ZMap.get (q + Z.of_nat j) (Mem.setN l q c) = ZMap.get (q + Z.of_nat j) (Mem.setN l q c')).
  { induction l as [| a l IH]; intros c c' q j Hj; cbn [List.length] in Hj; [ lia | ]. cbn [Mem.setN]. destruct j as [| j].
    - rewrite !Mem.setN_outside by (left; lia). rewrite Z.add_0_r, !ZMap.gss. reflexivity.
    - replace (q + Z.of_nat (S j)) with (q + 1 + Z.of_nat j) by lia. apply IH. lia. }
  apply K. cbn. exact L.
Qed.
Lemma pk_in : forall o, oc + 460 <= o < oc + 468 -> BhvStep.pmvok scr (ZMap.get o ((Mem.mem_contents pk) !! pool)).
Proof using HbC. intros o Ho. cbn [Mem.mem_contents pk]. unfold pk_c. rewrite PMap.gss. apply byt_ok. apply Mem.setN_in. rewrite byt_len. lia. Qed.
Lemma pk_load : forall ch b z, (b <> pool \/ z + size_chunk ch <= oc + 460 \/ oc + 468 <= z) -> Mem.load ch pk b z = Mem.load ch g b z.
Proof.
  Local Transparent Mem.load.
  intros ch b z H. unfold Mem.load. destruct (Mem.valid_access_dec pk ch b z Readable) as [A | A]; destruct (Mem.valid_access_dec g ch b z Readable) as [B | B];
    [ | exfalso; exact (B A) | exfalso; exact (A B) | reflexivity ].
  apply (f_equal (fun l => Some (decode_val ch l))). apply Mem.getN_exten. intros i Hi. rewrite <- size_chunk_conv in Hi.
  apply pk_out. intros (Eb & Hi2). destruct H as [H | [H | H]]; [ exact (H Eb) | lia | lia ].
Qed.
Lemma pk_cmd : Mem.valid_access g Mint32 pool (oc + 460) Readable -> Mem.load Mint32 pk pool (oc + 460) = Some (Vptr bC Ptrofs.zero).
Proof.
  intros Vg. unfold Mem.load. destruct (Mem.valid_access_dec pk Mint32 pool (oc + 460) Readable) as [A | A]; [ | exfalso; exact (A Vg) ].
  apply (f_equal Some). cbn [Mem.mem_contents pk]. unfold pk_c, byt. rewrite PMap.gss, Mem.setN_concat, encode_val_length.
  rewrite Mem.getN_setN_outside by (right; cbn; lia). rewrite <- (ObjAnchor.dec_enc bC Ptrofs.zero) at 2. apply (f_equal (decode_val Mint32)).
  change (size_chunk_nat Mint32) with (List.length (encode_val Mint32 (Vptr bC Ptrofs.zero))). apply Mem.getN_setN_same.
Qed.
Lemma pk_sidx : Mem.valid_access g Mint32 pool (oc + 464) Readable -> Mem.load Mint32 pk pool (oc + 464) = Some (Vint Int.zero).
Proof.
  intros Vg. unfold Mem.load. destruct (Mem.valid_access_dec pk Mint32 pool (oc + 464) Readable) as [A | A]; [ | exfalso; exact (A Vg) ].
  apply (f_equal Some). cbn [Mem.mem_contents pk]. unfold pk_c, byt. rewrite PMap.gss, Mem.setN_concat, encode_val_length.
  replace (oc + 460 + Z.of_nat (size_chunk_nat Mint32)) with (oc + 464) by (cbn; lia).
  change (size_chunk_nat Mint32) with (List.length (encode_val Mint32 (Vint Int.zero))). rewrite Mem.getN_setN_same. reflexivity.
Qed.
Lemma pfr_cel : forall b o, Pfr b o -> ~ cel b o.
Proof. intros b o (_ & N) (E & H). apply N. split; [ exact E | unfold ObjWorld.O_CMD, ObjWorld.O_STK; lia ]. Qed.
Lemma pk_unch : Mem.unchanged_on Pfr g pk.
Proof.
  constructor; [ apply Ple_refl | | ].
  - intros b o kk p _ _. rewrite pk_perm. reflexivity.
  - intros b o H _. exact (pk_out b o (pfr_cel b o H)).
Qed.
Lemma pk_nv : BhvStep.nvB scr g pk.
Proof using HbC.
  split.
  - intros b o kk p _. rewrite pk_perm. reflexivity.
  - intros b o _ _ Ne. destruct (cel_dec b o) as [(-> & Ho) | N]; [ exact (pk_in o Ho) | destruct (Ne (pk_out b o N)) ].
Qed.

(* the real memory still follows the overwritten ghost *)
Variable m : mem.
Hypothesis U : Mem.unchanged_on Pfr g m.
Hypothesis NV : BhvStep.nvB scr g m.
Variables (b0 : block) (o0 : ptrofs) (n0 : int).
Hypothesis Hb0 : scr b0.
Hypothesis L0 : Mem.load Mint32 g pool (oc + 460) = Some (Vptr b0 o0).
Hypothesis L1 : Mem.load Mint32 g pool (oc + 464) = Some (Vint n0).
Lemma dec_int : forall vl n mv, decode_val Mint32 vl = Vint n -> List.length vl = 4%nat -> In mv vl -> BhvStep.pmvok scr mv.
Proof.
  intros vl n mv D L I. destruct vl as [| a [| b [| c [| d [| e vl]]]]]; try discriminate L. clear L.
  unfold decode_val in D. destruct (proj_bytes [a; b; c; d]) as [bl |] eqn:PB.
  - assert (K : forall l bl', proj_bytes l = Some bl' -> In mv l -> exists x, mv = Byte x).
    { induction l as [| y l IH]; intros bl' P J; [ destruct J | ]. cbn [proj_bytes] in P. destruct y as [| x | v q j]; try discriminate P.
      destruct (proj_bytes l) as [bl2 |] eqn:P2; [ | discriminate P ]. destruct J as [<- | J]; [ exists x; reflexivity | exact (IH bl2 eq_refl J) ]. }
    destruct (K _ _ PB I) as (x & ->). exact Logic.I.
  - cbn [Val.load_result] in D. unfold proj_value in D. destruct a as [| x | v q j]; try discriminate D.
    destruct (check_value (size_quantity_nat Q32) v Q32 [Fragment v q j; b; c; d]) eqn:C; [ | discriminate D ].
    assert (Ev : v = Vint n) by (destruct v; try discriminate D; exact D). subst v.
    assert (K : forall k l, check_value k (Vint n) Q32 l = true -> In mv l -> exists q' j', mv = Fragment (Vint n) q' j').
    { induction k as [| k IH]; intros l P J; destruct l as [| y l]; try discriminate P; [ destruct J | ]. cbn [check_value] in P.
      destruct y as [| x | v' q' j']; try discriminate P. apply andb_prop in P as (P & P4). apply andb_prop in P as (P & _). apply andb_prop in P as (P & _).
      destruct (Val.eq (Vint n) v') as [<- | N]; [ | discriminate P ]. destruct J as [<- | J]; [ exists q', j'; reflexivity | exact (IH l P4 J) ]. }
    destruct (K _ _ C I) as (q' & j' & ->). exact Logic.I.
Qed.
Lemma old_ok : forall o, oc + 460 <= o < oc + 468 -> BhvStep.pmvok scr (ZMap.get o ((Mem.mem_contents g) !! pool)).
Proof using Hb0 L0 L1.
  intros o Ho. destruct (Z_lt_le_dec o (oc + 464)) as [H | H].
  - pose proof (Mem.load_result _ _ _ _ _ L0) as D.
    assert (I : In (ZMap.get o ((Mem.mem_contents g) !! pool)) (Mem.getN (size_chunk_nat Mint32) (oc + 460) ((Mem.mem_contents g) !! pool))) by (apply Mem.getN_in; cbn; lia).
    destruct (BhvStep.decode_ptr_frag Mint32 _ b0 o0 _ (eq_sym D) I) as (q & n & ->). exact Hb0.
  - pose proof (Mem.load_result _ _ _ _ _ L1) as D. eapply dec_int; [ symmetry; exact D | apply Mem.getN_length | apply Mem.getN_in; cbn; lia ].
Qed.
Lemma pkm_unch : Mem.unchanged_on Pfr pk m.
Proof using U.
  constructor; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | | ].
  - intros b o kk p HP Hv. rewrite pk_perm. exact (Mem.unchanged_on_perm _ _ _ U b o kk p HP Hv).
  - intros b o HP Hr. rewrite pk_perm in Hr. rewrite (Mem.unchanged_on_contents _ _ _ U b o HP Hr). symmetry. exact (pk_out b o (pfr_cel b o HP)).
Qed.
Lemma pkm_nv : BhvStep.nvB scr pk m.
Proof using NV Hb0 L0 L1.
  destruct NV as (PB & NC). split.
  - intros b o kk p Hb. rewrite (PB b o kk p Hb), pk_perm. reflexivity.
  - intros b o Hb Hr Ne. destruct (cel_dec b o) as [(-> & Ho) | N].
    + destruct (BhvStep.memval_eq_dec (ZMap.get o ((Mem.mem_contents m) !! pool)) (ZMap.get o ((Mem.mem_contents g) !! pool))) as [E | E]; [ rewrite E; exact (old_ok o Ho) | exact (NC pool o Hb Hr E) ].
    + rewrite (pk_out b o N) in Ne. exact (NC b o Hb Hr Ne).
Qed.
End ONE.

(* the overwriting commutes with a change elsewhere *)
Lemma pk_ch : forall (H : Z -> Prop) P k0 g g', oc = k0 * ObjWorld.OSZ -> PreKeep.CH pool k0 H P g g' -> PreKeep.CH pool k0 H P (pk g) (pk g').
Proof.
  intros H P k0 g g' E (U & (PB & NC) & NB). split; [ | split; [ split | exact NB ] ].
  - constructor; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | | ].
    + intros b o kk p HP Hv. rewrite !pk_perm. exact (Mem.unchanged_on_perm _ _ _ U b o kk p HP Hv).
    + intros b o HP Hr. rewrite pk_perm in Hr. destruct (cel_dec b o) as [(-> & Ho) | N]; [ rewrite !pk_at by exact Ho; reflexivity | ].
      rewrite !pk_out by exact N. exact (Mem.unchanged_on_contents _ _ _ U b o HP Hr).
  - intros b o kk p Hb. rewrite !pk_perm. exact (PB b o kk p Hb).
  - intros b o Hb Hr Ne. rewrite pk_perm in Hr. destruct (cel_dec b o) as [(-> & Ho) | N]; [ destruct Ne; rewrite !pk_at by exact Ho; reflexivity | ].
    rewrite !pk_out in Ne |- * by exact N. exact (NC b o Hb Hr Ne).
Qed.
End PK.
