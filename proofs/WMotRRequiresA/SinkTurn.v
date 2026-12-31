(* SinkTurn.v -- the whole update of a script whose height obj_w pins (ObjWorld.sink_ids).                                      *)
(* The ghost of ObjInv.INVk would break the pin while the update runs, and ObjFamily.Qfam excludes these scripts.  Here the     *)
(* ghost's slot runs a plain STAND-IN script Sd: the script cells are free in GR, so only the ghost knows.  Every keeper for a  *)
(* plain script then applies.  The pinned cells (y, oFlags, timer) are followed in the real memory by the caller.              *)
(*   pk       the ghost with the slot's command and stack index overwritten                                                    *)
(*   DW       the stage: a ghost with Pobjc whose slot runs Sd                                                                 *)
(*   dw_pre   holds after cur_obj_update's prologue                                                                            *)
(*   dw_hole  kept by a store of a non-pointer outside what PhiW and obj_w read                                                *)
(*   dw_*     DW is kept by the stores of the script's commands: ObjStep's stores of the ghost at Sd (its command keeps ask       *)
(*            ObjFamily.Qfam, which no state of a pinned script is in)                                                         *)
(*   sink_run the whole update, from the rows of the script machine at any invariant that gives DW and at the exit YP         *)
(*   dw_tail  after the tail the REAL memory has Pobjc, given the pins there                                                   *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjExit ObjFamily ObjPhase PreKeep PostKeep PostWalk TailRun PollKeep BhvStep ClearKeep StepFree SlotHole ObjAnchor SlotMore FpuFloor NvTab SurfXf EnvSwap ObjFlags StoreKeeps CannonKeep.
From SM64.Proofs.WMotRRequiresA Require SpawnRow SinkSwap.
From SM64.Proofs.WMotRRequiresA Require ObjStep SlotUpd SlotMore MarioCouV MarioTail GeoVals BuddyFit BhvKeep NonTerWalk FieldWinCensus ObjFld LidStep.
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
  rewrite Mem.getN_setN_outside by (left; cbn; lia). rewrite <- (ObjAnchor.dec_enc bC Ptrofs.zero) at 2. apply (f_equal (decode_val Mint32)).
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
    rewrite (pk_out g b o N), (pk_out g' b o N) in Ne. rewrite (pk_out g' b o N). exact (NC b o Hb Hr Ne).
Qed.
End PK.

(* ---- 2. the stage ---- *)
Definition free_c (a n : Z) : bool := (0 <=? a) && (a + n <=? 608)
  && forallb (fun r => (a + n <=? fst r) || (snd r <=? a)) ([(36, 40); (56, 84); (116, 118); (164, 168); (272, 276); (508, 512); (520, 524)] ++ SlotHole.SPWL).
Lemma free_in : forall a n x y, free_c a n = true -> In (x, y) ([(36, 40); (56, 84); (116, 118); (164, 168); (272, 276); (508, 512); (520, 524)] ++ SlotHole.SPWL) -> a + n <= x \/ y <= a.
Proof.
  intros a n x y Fr Hin. unfold free_c in Fr. apply andb_prop in Fr as (_ & F2). pose proof (proj1 (forallb_forall _ _) F2 _ Hin) as Q. cbn [fst snd] in Q.
  apply orb_prop in Q as [Q | Q]; apply Z.leb_le in Q; auto.
Qed.
Lemma free_bd : forall a n, free_c a n = true -> 0 <= a /\ a + n <= 608.
Proof. intros a n Fr. unfold free_c in Fr. apply andb_prop in Fr as (Fr & _). apply andb_prop in Fr as (F0 & F1). apply Z.leb_le in F0, F1. auto. Qed.
Lemma free_out : forall a n x y i, free_c a n = true -> In (x, y) ([(36, 40); (56, 84); (116, 118); (164, 168); (272, 276); (508, 512); (520, 524)] ++ SlotHole.SPWL) -> x <= i < y -> ~ a <= i < a + n.
Proof. intros a n x y i Fr Hin Hi. destruct (free_in a n x y Fr Hin); lia. Qed.
Lemma free_rd : forall a n x y i, free_c a n = true -> SlotHole.RDn x y -> x <= i < y -> ~ a <= i < a + n.
Proof.
  intros a n x y i Fr Hr Hi. pose proof (fun x y => free_out a n x y i Fr) as K. unfold SlotHole.RDn in Hr.
  destruct Hr as [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | Hr]]]]]];
  [ apply (K 56 84) | apply (K 118 136) | apply (K 164 168) | apply (K 272 276) | apply (K 304 312) | apply (K 508 512) | apply (K 520 524) ]; try lia; unfold SlotHole.SPWL; cbn [In app]; auto 30.
Qed.
Lemma free_spw : forall a n x y i, free_c a n = true -> SlotHole.SPW x y -> x <= i < y -> ~ a <= i < a + n.
Proof.
  intros a n x y i Fr Hr Hi. pose proof (fun x y => free_out a n x y i Fr) as K. unfold SlotHole.SPW in Hr.
  destruct Hr as [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | Hr]]]]]]]]]]]]]]];
  [ apply (K 4 20) | apply (K 96 108) | apply (K 118 136) | apply (K 160 172) | apply (K 244 248) | apply (K 276 288) | apply (K 304 312) | apply (K 324 328) | apply (K 332 336)
  | apply (K 356 368) | apply (K 392 396) | apply (K 460 528) | apply (K 536 540) | apply (K 604 608) | apply (K 0 2) | apply (K 48 52) ]; try lia; unfold SlotHole.SPWL; cbn [In app]; auto 30.
Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables (bco pool bcc : block) (k0 : Z).
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Notation cur := (BhvStep.cur bco pool oo).
Notation Vo := (BhvStep.Vo lp pool oo).
(* the real script and its stand-in *)
Variables S0 Sd : ident.
Notation sd := {| v_s := Sd; v_i := 0%nat; v_k := [] |}.
Hypothesis Tsd : exists s, s = sd /\ In s vm_tab.   (* docs/coq-traps.md, vm_tab *)
Hypothesis Ssd : exists b, Genv.find_symbol G Sd = Some b.
Hypothesis P0 : SF.plain S0.
Hypothesis Pd : SF.plain Sd.
Hypothesis L0 : In S0 ObjWorld.live_bhvs.
Hypothesis Ld : In Sd ObjWorld.live_bhvs.
Hypothesis C12 : In S0 ObjCensus.live12 <-> In Sd ObjCensus.live12.
Hypothesis Cpb : In S0 ObjWorld.pbc_ids <-> In Sd ObjWorld.pbc_ids.
Hypothesis Nsk : ~ In Sd ObjWorld.sink_ids.
Hypothesis Nfl : ~ In Sd ObjWorld.flg_ids.
Variables (ls : list nat) (hd : val).
Notation XS := (ObjStep.XN lp (ObjStep.XR lp bm ls) hd pool k0).
Definition GG (g : mem) : Prop := Pobjc g /\ Vo g sd /\ XS g.
Notation GR nb := (ObjRows.GR lp pool oo bcc nb).
Definition DW (m : mem) : Prop := exists nb, Ple nb (Mem.nextblock m) /\ cur m /\ exists g, GG g /\ GR nb g m.
(* lia reads every hypothesis: comparing the atoms [In S0 _] and [In Sd _] unfolds the lists and overflows the stack *)
Ltac lia := try clear Tsd; try clear Ssd; try clear P0; try clear Pd; try clear L0; try clear Ld; try clear C12; try clear Cpb; try clear Nsk; try clear Nfl; Lia.lia.
Lemma sd_nc : Sd <> ObjWorld.CANS.
Proof using Pd. intros E. apply (proj2 Pd). rewrite E. clear. unfold SF.named. cbn [In app]. auto 10. Qed.
Lemma sd_np : Sd <> ObjWorld.POLES.
Proof using Pd. intros E. apply (proj2 Pd). rewrite E. clear. unfold SF.named. cbn [In app]. auto 10. Qed.
Lemma sd_nl : Sd <> ObjWorld.LIDS.
Proof using Pd. intros E. apply (proj2 Pd). rewrite E. clear. unfold SF.named. cbn [In app]. auto 10. Qed.
Lemma sd_nt : forall x, In x ObjWorld.tab_scripts -> Sd <> x.
Proof using Pd. intros x Hx E. apply (proj2 Pd). rewrite E. unfold SF.named. apply in_or_app. right. exact Hx. Qed.
Lemma tsd : In sd vm_tab.
Proof using Tsd. destruct Tsd as (s & <- & H). exact H. Qed.
Lemma scr : forall b, BhvStep.scr_b lp b -> SafeB b.
Proof using Hsyms. exact (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)). Qed.
Lemma ne : forall i j x y, Genv.find_symbol G i = Some x -> Genv.find_symbol G j = Some y -> Pos.eqb i j = false -> x <> y.
Proof using. intros i j x y A B N ->. rewrite (Genv.genv_vars_inj _ _ _ A B), Pos.eqb_refl in N. discriminate N. Qed.
Lemma xs_st : forall g g1, Pobjc g -> Pobjc g1 ->
  (forall la, Genv.find_symbol G object_list_processor._gObjectListArray = Some la -> ObjWorld.rings g1 pool la = ObjWorld.rings g pool la) ->
  StepFree.sfr G g g1 -> XS g -> XS g1.
Proof using Hp.
  intros g g1 HP HP1 R F (HX & N). split; [ exact (ObjStep.xr_tr lp bm bc oc0 SafeB ls hd pool k0 g g1 HX HP1 R Hp) | ].
  exact (ObjStep.nxq_tr lp bm bc oc0 SafeB g g1 HP1 F (ObjStep.r9_same lp pool g g1 Hp R) N).
Qed.
Lemma xs_r : forall g la rs, XS g -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la -> ObjWorld.rings g pool la = Some rs -> In k0 (concat rs)
  /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k0 (nth i rs [])).
Proof using Hp Hk0.
  intros g la rs (HX & _) Sl R. split; [ | intros E; discriminate E ]. exact (ObjStep.xr_ring lp bm ls pool hd k0 g Hp Hk0 HX la rs Sl R).
Qed.

(* a slot at a state of Sd has no pin *)
Lemma no_run : forall g s, Vo g sd -> s <> Sd -> ObjWorld.runs G pool g k0 s = false.
Proof.
  intros g s V N. destruct (ObjWorld.runs G pool g k0 s) eqn:R; [ | reflexivity ].
  destruct N. symmetry. exact (proj1 (ObjStep.runs_Vo lp pool k0 g sd s V) R).
Qed.
Lemma sk_d : forall g, Vo g sd -> ObjWorld.sink_at G pool g k0.
Proof using Nsk. intros g V. apply ObjWorld.sink_other. intros s Hs. apply (no_run g s V). intros ->. exact (Nsk Hs). Qed.
Lemma fl_d : forall g, Vo g sd -> ObjWorld.flg_at G pool g k0.
Proof using Nfl. intros g V s Hs R. rewrite (no_run g s V) in R; [ discriminate R | intros ->; exact (Nfl Hs) ]. Qed.

Lemma pk_vo : forall g st bC, Vo g st -> Genv.find_symbol G Sd = Some bC -> Vo (pk pool oo bC g) sd.
Proof.
  intros g st bC ((b & _ & Lc) & Li & _) Sb. split; [ exists bC; split; [ exact Sb | ] | split ].
  - exact (pk_cmd pool oo bC g (Mem.load_valid_access _ _ _ _ _ Lc)).
  - exact (pk_sidx pool oo bC g (Mem.load_valid_access _ _ _ _ _ Li)).
  - intros n f E. destruct n; discriminate E.
Qed.
Lemma sd_sym : forall g st, Pobjc g -> Vo g st -> exists bC, Genv.find_symbol G Sd = Some bC /\ BhvStep.scr_b lp bC.
Proof using Ssd Tsd.
  intros g st _ _. destruct Ssd as (b & Sb). exists b. split; [ exact Sb | ].
  exists Sd. split; [ exact (in_map v_s vm_tab sd tsd) | exact Sb ].
Qed.
Lemma dis_ok : forall g st bC, Pobjc g -> In st vm_tab -> v_s st = S0 -> Vo g st -> XS g -> Genv.find_symbol G Sd = Some bC -> BhvStep.scr_b lp bC -> GG (pk pool oo bC g).
Proof using All.
  intros g st bC HP I E V X Sb Hb. pose proof (pk_vo g st bC V Sb) as V1. pose proof (pk_unch pool bcc oo bC g) as U.
  assert (P1 : Pobjc (pk pool oo bC g)).
  { apply (SinkSwap.relabel lp bm Hbm bc oc0 SafeB Hbc pool bcc k0 Hp Hcc scr g (pk pool oo bC g) (ObjStep.pc_of_P lp bm bc oc0 SafeB g HP) U (pk_nv lp pool oo bC Hb g) st sd Tsd
      (ObjExit.Vo_vm_at lp pool k0 g st V) (ObjExit.Vo_vm_at lp pool k0 _ sd V1)).
    - rewrite E. exact (conj P0 (conj Pd (conj Ld (conj (iff_sym C12) (iff_sym Cpb))))).
    - exact (sk_d _ V1).
    - exact (fl_d _ V1). }
  split; [ exact P1 | split; [ exact V1 | ] ]. apply (xs_st g); [ exact HP | exact P1 | | | exact X ].
  - intros la Sl. apply (SpawnRow.t_rings lp pool bcc la k0 Hp Hcc Sl g _ U). intros id b S. exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b HP S).
  - apply (StepFree.sfr_ld lp bm g _ (proj1 (proj2 HP))). intros b z _ K. apply pk_load. left. exact (StepFree.kb_ne G _ pool Hp eq_refl b K).
Qed.

(* a change of the ghost's slot in a hole that PhiW and obj_w do not read *)
Lemma gg_hole : forall (H : Z -> Prop) g g1, (forall i, H i -> 0 <= i < ObjWorld.OSZ) -> (forall a b i, SlotHole.RDn a b -> a <= i < b -> ~ H i) ->
  (forall a b i, SlotHole.SPW a b -> a <= i < b -> ~ H i) -> (forall i, 36 <= i < 40 -> ~ H i) -> (forall i, 116 <= i < 118 -> ~ H i) ->
  PreKeep.CH pool k0 H NoP g g1 -> GG g -> GG g1.
Proof using All.
  intros H g g1 B R S Y F C (HP & V & X).
  assert (V1 : Vo g1 sd) by exact (PreKeep.h_vo lp pool k0 H NoP B S g g1 C sd ltac:(cbn; lia) V).
  assert (P1 : Pobjc g1).
  { apply (PreKeep.hole_pc lp H12 bm Hbm bc oc0 SafeB Hbc pool k0 Hp Hk0 H NoP B R S g g1 C HP (fun la rs Sl Rg => proj1 (xs_r g la rs X Sl Rg))).
    - intros _ b o Sb Lc. exfalso. pose proof (no_run g1 ObjWorld.CANS V1) as Q. unfold ObjWorld.runs, ObjWorld.sym_is in Q. rewrite Lc, Sb, Pos.eqb_refl in Q.
      assert (NE : ObjWorld.CANS <> Sd) by (intros E; exact (sd_nc (eq_sym E))). discriminate (Q NE).
    - intros _. exact (fl_d g1 V1).
    - intros Rn. rewrite (no_run g _ V) in Rn; [ discriminate Rn | intros E; apply Nsk; rewrite <- E; exact ObjWorld.wspl_sink ].
    - unfold SlotHole.fb0. rewrite (PreKeep.h_ld pool k0 H NoP g g1 C); [ reflexivity | ]. intros _ i Hi. unfold ObjWorld.O_FLAGS in Hi. cbn [size_chunk] in Hi. apply F. lia.
    - intros gmo _ _ i Hi. exact (Y i Hi).
    - intros b [].
    - intros gp _ _ b []. }
  split; [ exact P1 | split; [ exact V1 | ] ]. apply (xs_st g g1 HP P1); [ | | exact X ].
  - exact (PreKeep.h_rings lp pool k0 Hp H NoP B S g g1 C).
  - exact (PreKeep.h_sfr lp bm pool k0 Hp H NoP g g1 C (proj1 (proj2 HP))).
Qed.

Lemma dw_pre : forall m0 m st, Pobjc m0 -> In st vm_tab -> v_s st = S0 -> Vo m0 st -> XS m0 -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> cur m ->
  SlotMore.PRE lp pool bcc k0 m0 m -> DW m.
Proof using All.
  intros m0 m st HP I E V X L Cu (g1 & (W1 & W2 & W3) & C). destruct (sd_sym m0 st HP V) as (bC & Sb & Hb).
  exists (Mem.nextblock m0). split; [ exact L | split; [ exact Cu | exists (pk pool oo bC g1) ] ]. split.
  - apply (gg_hole PH (pk pool oo bC m0) _ PreKeep.ph_B PreKeep.ph_R PreKeep.ph_S); [ unfold PreKeep.PreHole; intros; lia .. | | exact (dis_ok m0 st bC HP I E V X Sb Hb) ].
    exact (pk_ch pool oo bC PH NoP k0 m0 g1 eq_refl C).
  - destruct (PreKeep.h_vo lp pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C st (PollKeep.vm_depth st I) V) as ((b0 & S1 & Lc) & Li & _).
    split; [ exact W1 | split; [ exact (pkm_unch pool bcc oo bC g1 m W2) | ] ].
    exact (pkm_nv lp pool oo bC g1 m W3 b0 _ _ (ex_intro _ (v_s st) (conj (in_map v_s vm_tab st I) S1)) Lc Li).
Qed.

Lemma dw_pfr : forall m m', BhvStep.PfrN lp pool oo bcc m m' -> DW m -> DW m'.
Proof using Hco Hp Hcc.
  intros m m' (U & NV) (nb & L & C & g & HG & Lg & Ug & Ng). exists nb. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as N. split; [ exact (Ple_trans _ _ _ L N) | split ].
  - unfold BhvStep.cur in *. rewrite <- C. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
    + pose proof (Mem.load_valid_access _ _ _ _ _ C) as (P & _). exact (Mem.perm_valid_block _ _ _ _ _ (P 0 ltac:(cbn [size_chunk]; lia))).
    + intros i _. split; [ exact (ne _ _ _ _ Hco Hcc eq_refl) | intros (E & _); exact (ne _ _ _ _ Hco Hp eq_refl E) ].
  - exists g. split; [ exact HG | split; [ exact Lg | split; [ exact (Mem.unchanged_on_trans _ _ _ _ Ug U) | exact (BhvStep.nvB_trans _ _ _ _ Ng NV (Mem.unchanged_on_nextblock _ _ _ Ug)) ] ] ].
Qed.

(* one store of a non-pointer into the slot, off every cell PhiW and obj_w read *)
Lemma dw_store : forall m ch a v m', free_c a (size_chunk ch) = true -> BhvStep.cvok NoP ch v -> Mem.store ch m pool (oo + a) v = Some m' -> DW m -> DW m'.
Proof using All.
  intros m ch a v m' Fr Cv St (nb & L & C & g & HG & HR). pose proof HG as (HP & _).
  pose proof (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ HP Hp) as Vg.
  destruct (ObjRows.gr_st lp pool oo bcc nb g m ch (oo + a) v m' HR Vg St) as (g1 & Sg & HR1 & _).
  exists nb. split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ St); exact L | split ].
  - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact C | left; exact (ne _ _ _ _ Hco Hp eq_refl) ].
  - exists g1. split; [ | exact HR1 ].
    apply (gg_hole (fun i => a <= i < a + size_chunk ch) g g1); [ | | | | | | exact HG ].
    + intros i Hi. pose proof (free_bd a _ Fr). change ObjWorld.OSZ with 608. lia.
    + intros x y i. exact (free_rd a _ x y i Fr).
    + intros x y i. exact (free_spw a _ x y i Fr).
    + intros i. apply (free_out a _ 36 40 i Fr). left. reflexivity.
    + intros i. apply (free_out a _ 116 118 i Fr). right. right. left. reflexivity.
    + split; [ | split; [ exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ Sg Cv) | exact (Mem.nextblock_store _ _ _ _ _ _ Sg) ] ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi N. apply N. split; [ reflexivity | lia ].
Qed.

(* the pins of the real script, read in the real memory when the loop has exited: past its first word a splash is at -11000 *)
Definition YP (m : mem) : Prop :=
  (S0 <> ObjWorld.WSPL -> exists f, Mem.load Mfloat32 m pool (oo + O_POSY) = Some (Vsingle f) /\ ObjWorld.low_ok S0 f = true)
  /\ (S0 = ObjWorld.WSPL -> Mem.load Mfloat32 m pool (oo + O_POSY) = Some (WMotRWorld.f32z (-11000)))
  /\ (In S0 ObjWorld.vel_ids -> ObjWorld.vel_at pool m k0)
  /\ exists f, Mem.load Mint32 m pool (oo + 140) = Some (Vint f) /\ Int.and f (ObjWorld.msk S0) = Int.zero.
Definition ycell (a : Z) : Prop := a = O_POSY \/ a = 140 \/ a = 176 \/ a = 228.
Lemma yp_pins : forall m st, Vo m st -> v_s st = S0 -> YP m -> ObjWorld.sink_at G pool m k0 /\ ObjWorld.flg_at G pool m k0.
Proof.
  intros m st V E (Y1 & Y2 & Y3 & Fl). assert (R : forall s, ObjWorld.runs G pool m k0 s = true -> s = S0) by (intros s Rs; rewrite <- E; symmetry; exact (proj1 (ObjStep.runs_Vo lp pool k0 m st s V) Rs)).
  split; [ split | ].
  - intros s Hs N Rs. rewrite (R s Rs) in N |- *. exact (Y1 N).
  - intros Rs. left. exact (Y2 (eq_sym (R _ Rs))).
  - intros s Hs Rs. rewrite (R s Rs). exact (conj Fl Y3).
Qed.
Lemma yp_ld : forall m m1, (forall ch a, ycell a -> size_chunk ch = 4 -> Mem.load ch m1 pool (oo + a) = Mem.load ch m pool (oo + a)) -> YP m -> YP m1.
Proof.
  intros m m1 K (Y1 & Y2 & Y3 & f & L & Z). split; [ | split; [ | split ] ].
  - intros N. destruct (Y1 N) as (g & Lg & Og). exists g. split; [ | exact Og ]. etransitivity; [ | exact Lg ]. apply K; [ left | ]; reflexivity.
  - intros E. etransitivity; [ | exact (Y2 E) ]. apply K; [ left | ]; reflexivity.
  - intros I. destruct (Y3 I) as ((g & Lg & Fg) & (h & Lh & Fh)). split; [ exists g; split; [ | exact Fg ] | exists h; split; [ | exact Fh ] ].
    + etransitivity; [ | exact Lg ]. apply K; [ right; right; left | ]; reflexivity.
    + etransitivity; [ | exact Lh ]. apply K; [ right; right; right | ]; reflexivity.
  - exists f. split; [ | exact Z ]. etransitivity; [ | exact L ]. apply K; [ right; left | ]; reflexivity.
Qed.
Lemma Npg : pool <> bco. Proof. exact (ne _ _ _ _ Hp Hco eq_refl). Qed.
Lemma Nbp : bcc <> pool. Proof. exact (ne _ _ _ _ Hcc Hp eq_refl). Qed.
Lemma Nbg : bcc <> bco. Proof. exact (ne _ _ _ _ Hcc Hco eq_refl). Qed.
Notation gsv := (NvTab.gsv_safe lp SafeB Hsyms).
Notation xsf := (fun g g1 HP HP1 R _ _ F X => xs_st g g1 HP HP1 R F X).

Theorem dw_tail : forall m st' le t le' m' out, DW m -> In st' vm_tab -> v_s st' = S0 -> Vo m st' -> YP m ->
  exec_stmt function_entry2 G empty_env le m BhvStep.COU_POST t le' m' out -> Pobjc m' /\ Vo m' st' /\ DW m'.
Proof using All.
  intros m st' le t le' m' out (nb & L & C & g & HG & HR) I' E' V' Y X. pose proof HG as (HP & V & HX).
  assert (HN : PostKeep.NF lp bm bc oc0 SafeB bco pool bcc k0 sd nb XS g g m sd)
    by exact (conj HP (conj V (conj HX (conj (PreKeep.ch_refl _ _ _ _ g) (conj HR (conj C (conj L (conj tsd eq_refl)))))))).
  pose proof (PostKeep.rcs_m lp H12 Hsq bm Hbm bc oc0 SafeB Hbc Hoc0 scr gsv bco pool bcc k0 Hco Hp Hcc Hk0 Npg Nbp Nbg sd nb XS Tsd Nsk xs_r xsf g g m sd HN) as Rc.
  assert (Vm : Mem.valid_block m pool).
  { destruct (PostKeep.st_vg lp bm bc oc0 SafeB bco pool bcc k0 Hp Hcc sd nb XS g g m sd HN) as (_ & Vg & _). exact (Plt_Ple_trans _ _ _ Vg (Ple_trans _ _ _ (proj1 HR) L)). }
  destruct (TailRun.tail_run lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp le m t le' m' out (conj C Vm) Rc X) as (f & mC & Lf & (Hcu2 & _) & Ct & NV & LN & KF & HA & HU).
  assert (Fl : Int.and f (ObjWorld.msk S0) = Int.zero) by (destruct Y as (_ & _ & _ & f' & L' & Z'); rewrite Lf in L'; injection L' as ->; exact Z').
  pose proof (HU _ _ _ PostWalk.mid_pin (PostKeep.kb_pin_ok f (ObjFlags.msk_moves _ _ Fl))) as U.
  pose proof (PostKeep.pin_step lp H12 Hsq bm Hbm bc oc0 SafeB Hbc Hoc0 scr gsv bco pool bcc k0 Hco Hp Hcc Hk0 Npg Nbp Nbg sd nb XS Tsd Nsk xs_r xsf g g m mC sd HN NV LN KF
    (TailRun.Hol PostWalk.XBp) PostKeep.hol_pin (fun i Hi => or_introl Hi) U) as PS.
  assert (N1 : v_s sd <> ObjWorld.MARIOS) by exact (sd_nt _ ltac:(right; right; left; reflexivity)).
  assert (N2 : v_s sd <> ObjWorld.CANS) by exact sd_nc.
  destruct (PS (fun E => False_ind _ (N1 E)) (fun E => False_ind _ (N2 E))) as (Hp2 & HV2 & HX2).
  assert (HK : PostKeep.HOK (TailRun.Hol PostWalk.XBp)) by (intros i Hi; exact (PostKeep.ph_X i (PostKeep.hol_pin i Hi))).
  pose proof (PostKeep.st_gr lp H12 Hsq bm Hbm bc oc0 SafeB Hbc Hoc0 scr gsv bco pool bcc k0 Hco Hp Hcc Hk0 Npg Nbp Nbg sd nb XS Tsd Nsk xs_r xsf g g m mC sd HN NV LN KF _ HK U) as Hgr2.
  assert (KU : forall ch a, ycell a \/ 460 <= a /\ a + size_chunk ch <= 502 -> size_chunk ch <= 4 -> Mem.load ch mC pool (oo + a) = Mem.load ch m pool (oo + a)).
  { intros ch a Ha Sz. apply (TailRun.un_ld pool oo _ m mC ch a U Vm). intros i Hi Hh. pose proof (size_chunk_pos ch). unfold ycell, O_POSY, RAW_OFF in Ha.
    pose proof (PostKeep.hol_pin i Hh) as Q. unfold PostKeep.PH, PostWalk.TH, PostWalk.LH in Q. lia. }
  assert (HVC : Vo mC st').
  { destruct V' as ((b & Sb & Lc) & Li & Lk). pose proof (PollKeep.vm_depth st' I') as Dp. split; [ exists b; split; [ exact Sb | ] | split ].
    - unfold ObjWorld.O_CMD in *. rewrite KU; [ exact Lc | right; cbn [size_chunk]; lia | cbn [size_chunk]; lia ].
    - unfold ObjWorld.O_SIDX in *. rewrite KU; [ exact Li | right; cbn [size_chunk]; lia | cbn [size_chunk]; lia ].
    - intros n fr En. pose proof (Lk n fr En) as Q. assert (Hn : (n < List.length (v_k st'))%nat) by (apply nth_error_Some; rewrite En; discriminate).
      assert (KS : Mem.load Mint32 mC pool (oo + ObjWorld.O_STK + 4 * (Z.of_nat (List.length (v_k st')) - 1 - Z.of_nat n)) = Mem.load Mint32 m pool (oo + ObjWorld.O_STK + 4 * (Z.of_nat (List.length (v_k st')) - 1 - Z.of_nat n)))
        by (rewrite <- !Z.add_assoc; apply KU; unfold ObjWorld.O_STK; cbn [size_chunk]; lia).
      destruct fr; rewrite ?KS; exact Q. }
  destruct (PostKeep.ctr_step lp H12 Hsq bm Hbm bc oc0 SafeB Hbc Hoc0 scr gsv bco pool bcc k0 Hco Hp Hcc Hk0 Npg Nbp Nbg sd nb XS Tsd Nsk xs_r xsf _ mC m' sd st' tsd I' Hp2 HV2 HX2 Hgr2 Hcu2 HVC Ct)
    as (g3 & Hp3 & HV3 & HX3 & Hgr3 & Hcu3 & HVm & NBm & _).
  assert (Y1 : YP m').
  { apply (yp_ld mC); [ | apply (yp_ld m); [ intros ch a Ha Sz; apply KU; [ left; exact Ha | lia ] | exact Y ] ].
    intros ch a _ _. destruct Ct as [-> | (id & b & i & Hid & Sb & St)]; [ reflexivity | ].
    apply (Mem.load_store_other _ _ _ _ _ _ St). left. intros E. subst b. pose proof (Genv.genv_vars_inj G _ _ Sb Hp) as E. subst id.
    unfold PostWalk.CTRS in Hid. cbn [In] in Hid. repeat (destruct Hid as [Hid | Hid]; [ discriminate Hid | ]). exact Hid. }
  destruct (yp_pins m' st' HVm E' Y1) as (Sk & Fk).
  split; [ | split; [ exact HVm | exists nb; split; [ rewrite NBm; exact (Ple_trans _ _ _ L LN) | split; [ exact Hcu3 | exists g3; exact (conj (conj Hp3 (conj HV3 HX3)) Hgr3) ] ] ] ].
  destruct Hgr3 as (_ & U3 & NV3).
  apply (SinkSwap.relabel lp bm Hbm bc oc0 SafeB Hbc pool bcc k0 Hp Hcc scr g3 m' (ObjStep.pc_of_P lp bm bc oc0 SafeB g3 Hp3) U3 NV3 sd st' (ex_intro _ st' (conj eq_refl I'))
    (ObjExit.Vo_vm_at lp pool k0 g3 sd HV3) (ObjExit.Vo_vm_at lp pool k0 m' st' HVm)); [ | exact Sk | exact Fk ].
  rewrite <- E' in P0, L0, C12, Cpb. exact (conj Pd (conj P0 (conj L0 (conj C12 Cpb)))).
Qed.

(* ---- 3. the commands ---- *)
Hypothesis Bsd : exists w, word_at Sd 0 = Some w /\ Z.shiftr w 24 = 0.   (* ObjStep.begin_g asks a state that begins; it reads only oBehavior *)
Notation QS := (fun st : vst => v_s st = S0).
Notation DWi := (fun _ : vst => DW).
Notation XF := (ObjStep.XN lp (ObjStep.XR lp bm ls)).
Lemma ghk : forall m, DW m -> exists nb g, Ple nb (Mem.nextblock m) /\ cur m /\ GG g /\ GR nb g m /\ (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b).
Proof using. intros m (nb & L & C & g & HG & HR). exists nb, g. split; [ exact L | split; [ exact C | split; [ exact HG | split; [ exact HR | ] ] ] ]. intros id b S. exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b (proj1 HG) S). Qed.
Lemma dw_cur : forall m, DW m -> cur m.
Proof using. intros m (_ & _ & C & _). exact C. Qed.
(* one store, where the ghost keeps GG and reads what the real memory reads *)
Lemma dw_st : forall m ch z v m', DW m -> Mem.store ch m pool z v = Some m' ->
  (forall g g1, GG g -> (forall ch j off, 0 <= off -> off + size_chunk ch <= 608 -> (j <> k0 \/ off + size_chunk ch <= 460 \/ 502 <= off) ->
       Mem.load ch m pool (j * ObjWorld.OSZ + off) = Mem.load ch g pool (j * ObjWorld.OSZ + off)) -> Mem.store ch g pool z v = Some g1 -> GG g1) -> DW m'.
Proof using Hco Hp Hcc.
  intros m ch z v m' D St K. destruct (ghk m D) as (nb & g & L & C & HG & HR & Va).
  destruct (ObjRows.gr_st lp pool oo bcc nb g m ch z v m' HR (Va _ _ Hp) St) as (g1 & Sg & HR1 & _).
  exists nb. split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ St); exact L | split ].
  - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact C | left; exact (ne _ _ _ _ Hco Hp eq_refl) ].
  - exists g1. split; [ | exact HR1 ]. apply (K g g1 HG); [ | exact Sg ]. intros ch0 j off A B E. exact (SpawnRow.tslot lp pool bcc k0 Hp Hcc g m (proj1 (proj2 HR)) Va ch0 j off A B E).
Qed.
Notation xst := (ObjStep.xn_st lp bm bc oc0 SafeB _ (ObjStep.xr_st lp bm bc oc0 SafeB ls)).
Notation xri := (ObjStep.xn_ring lp _ (ObjStep.xr_ring lp bm ls)).
Lemma ld_f : forall m g f, (forall ch j off, 0 <= off -> off + size_chunk ch <= 608 -> (j <> k0 \/ off + size_chunk ch <= 460 \/ 502 <= off) ->
       Mem.load ch m pool (j * ObjWorld.OSZ + off) = Mem.load ch g pool (j * ObjWorld.OSZ + off)) -> 0 <= f < 81 ->
  Mem.load Mint32 m pool (oo + 136 + 4 * f) = Mem.load Mint32 g pool (oo + 136 + 4 * f).
Proof. intros m g f K H. rewrite <- !Z.add_assoc. apply K; [ lia | cbn [size_chunk]; lia | right; left; cbn [size_chunk]; lia ]. Qed.
Lemma flg_own : forall g g1 ch f v, Vo g sd -> Mem.store ch g pool (oo + 136 + 4 * f) v = Some g1 -> size_chunk ch <= 4 -> 0 <= f <= 80 ->
  ObjWorld.flg_at G pool g k0 -> ObjWorld.flg_at G pool g1 k0.
Proof using Nfl.
  intros g g1 ch f v V Sg Sz Hf _ s Hs R. exfalso. rewrite (ObjFlags.runs_st G pool g g1 ch k0 f v s Sg Sz Hf k0) in R.
  rewrite (no_run g s V) in R; [ discriminate R | intros ->; exact (Nfl Hs) ].
Qed.
Lemma dw_bb : forall m old m', DW m -> Mem.store Mint16signed m pool (oo + 2) (Vint old) = Some m' -> DW m'.
Proof using All.
  intros m old m1 D S. apply (dw_st m _ _ _ m1 D S). intros g g1 HG _ Sg.
  exact (ObjStep.gfl_g lp bm Hbm bc oc0 SafeB Hbc XF xst pool hd k0 sd g g1 old Hp Hk0 (PollKeep.vm_depth sd tsd) HG Sg).
Qed.
(* a store into a field of the slot that obj_w does not read; field 1 (oFlags) is one of them: only the caller follows it *)
Lemma dw_win : forall m ch f v m', DW m -> In f FieldWinCensus.win_fields_ow -> size_chunk ch <= 4 -> BhvStep.cvok NoP ch v ->
  Mem.store ch m pool (oo + 136 + 4 * f) v = Some m' -> DW m'.
Proof using All.
  intros m ch f v m1 D If Sz Cv S. apply (dw_st m _ _ _ m1 D S). intros g g1 HG _ Sg. destruct (ObjFld.field_dn f If) as (F1 & F2 & _).
  refine (ObjStep.fld_win_g lp bm Hbm bc oc0 SafeB Hbc XF xst pool hd k0 sd g g1 ch f v Hp Hk0 tsd If Sz Cv HG Sg _ (fun I => Nsk (ObjWorld.vel_sink _ I))).
  intros _. apply (flg_own g g1 ch f v (proj1 (proj2 HG)) Sg Sz). lia.
Qed.
Lemma dw_f5 : forall m v m', DW m -> Mem.store Mint32 m pool (oo + 156) (Vint v) = Some m' -> DW m'.
Proof using All.
  intros m v m1 D S. replace (oo + 156) with (oo + 136 + 4 * 5) in S by lia. apply (dw_st m _ _ _ m1 D S). intros g g1 HG _ Sg.
  refine (ObjStep.fld_g lp bm Hbm bc oc0 SafeB Hbc XF xst pool hd k0 k0 sd g g1 _ _ _ 156 160 Hp Hk0 Hk0 (PollKeep.vm_depth sd tsd) _ _ _ HG Sg _);
    [ | cbn [size_chunk]; lia | exact I | exact (ObjFlags.flg_st G pool g g1 _ k0 5 _ Sg ltac:(cbn [size_chunk]; lia) ltac:(lia) (fun E => ltac:(discriminate E)) (fun E => ltac:(exfalso; lia))) ].
  split; [ lia | split; [ lia | ] ]. intros off e A _ _. exact A.
Qed.
Lemma dw_deact : forall m m', DW m -> Mem.store Mint16signed m pool (oo + ObjWorld.O_FLAGS) (Vint Int.zero) = Some m' -> DW m'.
Proof using All.
  intros m m1 D S. apply (dw_st m _ _ _ m1 D S). intros g g1 (HP & V & X) _ Sg.
  assert (P1 : Pobjc g1).
  { apply (ObjStep.P_of_pc lp bm bc oc0 SafeB g1).
    apply (StoreKeeps.deact_pc lp bm Hbm bc oc0 SafeB Hbc pool k0 Hp g g1 Sg (ObjStep.pc_of_P lp bm bc oc0 SafeB g HP));
      apply (no_run g _ V); intros E; symmetry in E; revert E; [ apply sd_nt; right; right; left; reflexivity | apply sd_nt; right; right; right; left; reflexivity
      | apply sd_nt; left; reflexivity | exact sd_np | exact sd_nc ]. }
  assert (O : forall ch b z, b <> pool \/ z + size_chunk ch <= oo + 116 \/ oo + 118 <= z -> Mem.load ch g1 b z = Mem.load ch g b z)
    by (intros ch b z H; apply (Mem.load_store_other _ _ _ _ _ _ Sg); unfold ObjWorld.O_FLAGS; cbn [size_chunk]; lia).
  split; [ exact P1 | split ].
  - destruct V as ((b & Sb & Lc) & Li & Lk). split; [ exists b; split; [ exact Sb | ] | split ].
    + rewrite O; [ exact Lc | right; right; unfold ObjWorld.O_CMD; lia ].
    + rewrite O; [ exact Li | right; right; unfold ObjWorld.O_SIDX; lia ].
    + intros n f E. destruct n; discriminate E.
  - apply (xs_st g g1 HP P1); [ | exact (StepFree.sfr_store lp bm g g1 _ _ pool _ _ (proj1 (proj2 HP)) Hp eq_refl Sg) | exact X ].
    intros la Sl. apply CannonKeep.rings_eq'.
    + intros j off Hoff. unfold ObjWorld.ld32. rewrite !Interp.CMem.load_eq. apply O. right.
      unfold ObjWorld.OSZ, ObjWorld.O_PREV, ObjWorld.O_NEXT in *. cbn [In size_chunk] in *. lia.
    + intros z. unfold ObjWorld.ld32. rewrite !Interp.CMem.load_eq. apply O. left. exact (ne _ _ _ _ Sl Hp eq_refl).
Qed.
(* slot k0's parent: a slot *)
Lemma par_slot : forall g po, GG g -> Mem.load Mint32 g pool (oo + 104) = Some (Vptr pool (Ptrofs.repr po)) -> 0 <= po <= 145312 -> exists j, 0 <= j < ObjWorld.NSLOT /\ po = j * ObjWorld.OSZ.
Proof using Hp Hk0.
  intros g po HG Lp Hpo.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 HG)))))) as (pool' & la & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
  rewrite Hp in S1. injection S1 as <-. destruct (proj1 (ObjWorld.ow_par _ _ _ _ _ _ _ _ _ _ _ _ C) k0 (proj1 (xs_r g la rs (proj2 (proj2 HG)) S2 (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)))) as [Lz | (j & Hj & Lj)]; unfold ObjWorld.O_PARENT in *.
  - rewrite Lp in Lz. discriminate Lz.
  - exists j. split; [ exact Hj | ]. rewrite Lp in Lj. unfold ObjWorld.slot_v in Lj.
    apply (f_equal (fun ov => match ov with Some (Vptr _ o) => Ptrofs.unsigned o | _ => 0 end)) in Lj.
    rewrite !Ptrofs.unsigned_repr in Lj by (change Ptrofs.max_unsigned with 4294967295; unfold ObjWorld.OSZ, ObjWorld.NSLOT in *; lia). exact Lj.
Qed.
Lemma dw_pbc : forall m po f i m', DW m -> Mem.load Mint32 m pool (oo + 104) = Some (Vptr pool (Ptrofs.repr po)) -> 0 <= po <= 145312 ->
  In f FieldWinCensus.win_fields_ow -> ~ In f [1; 10; 23] -> Mem.store Mint32 m pool (po + 136 + 4 * f) (Vint i) = Some m' -> DW m'.
Proof using All.
  intros m po f i m1 D Lp Hpo If N1 S. apply (dw_st m _ _ _ m1 D S). intros g g1 HG K Sg. pose proof (ObjFld.field_dn f If) as Hd. pose proof Hd as (F1 & F2 & _).
  rewrite (K Mint32 k0 104 ltac:(lia) ltac:(cbn [size_chunk]; lia) ltac:(right; left; cbn [size_chunk]; lia)) in Lp.
  destruct (par_slot g po HG Lp Hpo) as (j & Hj & ->).
  refine (ObjStep.fld_g lp bm Hbm bc oc0 SafeB Hbc XF xst pool hd k0 j sd g g1 _ _ _ (136 + 4 * f) (140 + 4 * f) Hp Hk0 Hj (PollKeep.vm_depth sd tsd) Hd _ _ HG Sg _);
    [ cbn [size_chunk]; lia | exact I | ].
  exact (ObjFlags.flg_st G pool g g1 _ j f _ Sg ltac:(cbn [size_chunk]; lia) ltac:(lia) (fun E => False_ind _ (N1 ltac:(cbn [In]; lia))) (fun E => False_ind _ (N1 ltac:(cbn [In]; lia)))).
Qed.
Lemma dw_par51 : In S0 ObjWorld.pbc_ids -> forall m, DW m -> exists po, Mem.load Mint32 m pool (oo + 104) = Some (Vptr pool (Ptrofs.repr po))
  /\ 0 <= po <= 145312 /\ (po = oo \/ po + 608 <= oo \/ oo + 608 <= po).
Proof using All.
  intros Ip m D. destruct (ghk m D) as (nb & g & _ & _ & HG & HR & Va). pose proof HG as (HP & V & X).
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 HP))))) as (pool' & la & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
  rewrite Hp in S1. injection S1 as <-. pose proof (proj1 (xs_r g la rs X S2 (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C))) as Hkr.
  destruct (ObjWorld.ow_par _ _ _ _ _ _ _ _ _ _ _ _ C) as (_ & P2).
  destruct (P2 k0 Sd Hkr (proj1 Cpb Ip) (proj2 (ObjStep.runs_Vo lp pool k0 g sd Sd V) eq_refl)) as (j & Hj & Lj). unfold ObjWorld.O_PARENT, ObjWorld.slot_v in Lj.
  exists (j * ObjWorld.OSZ). split.
  - rewrite <- Lj. exact (SpawnRow.tslot lp pool bcc k0 Hp Hcc g m (proj1 (proj2 HR)) Va Mint32 k0 104 ltac:(lia) ltac:(cbn [size_chunk]; lia) ltac:(right; left; cbn [size_chunk]; lia)).
  - unfold ObjWorld.OSZ, ObjWorld.NSLOT in *. split; [ lia | ]. destruct (Z.lt_trichotomy j k0) as [L | [-> | L]]; [ right; left; lia | left; reflexivity | right; right; lia ].
Qed.
Lemma vp_m : forall g m nb b z, GR nb g m -> Mem.valid_block g b -> Mem.valid_pointer g b z = true -> Mem.valid_pointer m b z = true.
Proof. intros g m nb b z (_ & _ & (P & _)) V H. apply Mem.valid_pointer_nonempty_perm in H. apply Mem.valid_pointer_nonempty_perm. exact (proj2 (P b z Cur Nonempty V) H). Qed.
Lemma dw_begin : BhvStep.begin_ok lp pool oo DWi QS.
Proof using All.
  intros m st w D _ _ _ _. destruct Bsd as (w0 & Hw0 & Ho0). destruct (ghk m D) as (nb & g & _ & _ & HG & HR & Va).
  destruct (ObjStep.begin_g lp bm bc oc0 SafeB XF xri pool hd k0 sd Hp Hk0 g sd w0 HG tsd (conj eq_refl (conj Ld (conj (fun E => E) Nsk))) Hw0 Ho0) as (bb & ob & L & Vp & B3).
  exists bb, ob. split; [ rewrite <- L; exact (SpawnRow.tslot lp pool bcc k0 Hp Hcc g m (proj1 (proj2 HR)) Va Mint32 k0 524 ltac:(lia) ltac:(cbn [size_chunk]; lia) ltac:(right; right; lia)) | ].
  split; [ apply (vp_m g m nb _ _ HR); [ | exact Vp ]; apply Mem.valid_pointer_nonempty_perm in Vp; exact (Mem.perm_valid_block _ _ _ _ _ Vp) | ].
  intros id Hi. destruct (B3 id Hi) as (bs & Sb & N & V). exists bs. split; [ exact Sb | split; [ exact N | exact (vp_m g m nb _ _ HR (Va _ _ Sb) V) ] ].
Qed.
(* a height store: the stand-in has no height pin *)
Lemma dw_y : forall m f m', DW m -> Mem.store Mfloat32 m pool (oo + O_POSY) (Vsingle f) = Some m' -> DW m'.
Proof using All.
  intros m f m' D S. apply (dw_st m _ _ _ m' D S). intros g g1 HG K Sg.
  refine (ObjStep.tp_gp lp bm Hbm bc oc0 SafeB Hbc XF xst xri pool hd k0 sd g g1 Mfloat32 (Vsingle f) _ Hp Hk0 tsd _ Nsk eq_refl I _ HG Sg).
  - exact (sd_nt _ ltac:(right; right; left; reflexivity)).
  - right. split; [ left; unfold O_POSY, RAW_OFF; lia | split; [ exact (proj1 Pd) | try exact (sd_nt _ ltac:(right; left; reflexivity)); exact (sd_nt _ ltac:(right; right; right; left; reflexivity)) ] ].
Qed.
Lemma ld_gm : forall g m nb id b, GR nb g m -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b) -> Genv.find_symbol G id = Some b ->
  Pos.eqb id object_list_processor._gObjectPool = false -> Pos.eqb id behavior_script._gCurBhvCommand = false -> forall ch z, Mem.load ch m b z = Mem.load ch g b z.
Proof.
  intros g m nb id b HR Va S N1 N2 ch z. apply (SpawnRow.tsym lp pool bcc k0 Hp Hcc g m (proj1 (proj2 HR)) Va id b S). unfold SpawnRow.off2.
  apply andb_true_intro. split; apply negb_true_iff; [ exact N1 | exact N2 ].
Qed.
Lemma dw_env : forall m, DW m -> GeoVals.env_null G m.
Proof using Hp Hcc.
  intros m D b Sb. destruct (ghk m D) as (nb & g & _ & _ & ((_ & Ph & _) & _) & HR & Va).
  rewrite (ld_gm g m nb _ b HR Va Sb eq_refl eq_refl). exact (BuddyFit.env_of lp g (BuddyFit.phi_lvl lp bm g Ph) b Sb).
Qed.
Lemma dw_bw : forall m, DW m -> SlotUpd.BW lp pool bco k0 m.
Proof using All.
  intros m D. destruct (ghk m D) as (nb & g & _ & C & HG & HR & Va). pose proof HG as (HP & V & X).
  assert (HI : ObjInv.INVk lp bm bc oc0 SafeB bco pool oo bcc sd (Mem.nextblock m) XS sd m).
  { pose proof sd_nc as Nc.
    pose proof sd_nl as Nl.
    destruct D as (nb1 & L1 & _ & g1 & HG1 & (R1 & R2)). split; [ apply Ple_refl | split; [ exact C | split; [ exact (fun H => H) | split; [ exact (ObjInv.hl_vac sd pool oo sd m Nl) | ] ] ] ].
    exists g1. split; [ left; split; [ intros E; exfalso; exact (Nc E) | exact HG1 ] | split; [ exact (Ple_trans _ _ _ R1 L1) | exact R2 ] ]. }
  destruct (ObjInv.inv_scr lp bm bc oc0 SafeB bco pool oo bcc Hcc Hp (SlotUpd.scr_pool lp pool Hp) sd (Mem.nextblock m) XS sd m HI) as (S1 & S2).
  pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo' & sdp & gdi & rs & fs & E1 & E2 & _ & _ & _ & _ & _ & W)).
  rewrite Hp in E1. injection E1 as <-. destruct (ObjWorld.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ W) as (B & B3).
  destruct (B k0 (proj1 (xs_r g la rs X E2 (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W)))) as (id & Hid & b & Sb & Lb).
  constructor; [ exact S1 | exact S2 | exact C | | ].
  - exists id. split; [ exact Hid | exists b; split; [ exact Sb | ] ]. rewrite <- Lb.
    exact (SpawnRow.tslot lp pool bcc k0 Hp Hcc g m (proj1 (proj2 HR)) Va Mint32 k0 ObjWorld.O_BHV ltac:(unfold ObjWorld.O_BHV; lia) ltac:(unfold ObjWorld.O_BHV; cbn [size_chunk]; lia) ltac:(right; right; unfold ObjWorld.O_BHV; lia)).
  - intros i Hi. destruct (B3 i Hi) as (b3 & v3 & S3 & L3 & P3). exists b3, v3. split; [ exact S3 | split; [ | exact P3 ] ]. rewrite <- L3.
    apply (SpawnRow.tl pool bcc k0 g m (proj1 (proj2 HR))); [ exact (Va _ _ S3) | exact (BhvKeep.bh3_ne lp i b3 _ _ Hi S3 Hcc eq_refl) | left; exact (BhvKeep.bh3_ne lp i b3 _ _ Hi S3 Hp eq_refl) ].
Qed.
Lemma dw_pfk : forall m m', BhvStep.PfkN lp pool oo bcc m m' -> DW m -> DW m'.
Proof using Hco Hp Hcc. intros m m' H. apply dw_pfr. eapply BhvStep.pfk_n; [ exact Npg | exact Nbp | exact Nbg | exact H ]. Qed.

(* ---- 4. the whole update ---- *)
Section RUN.
Variables IST ISTx : nat -> mem -> Prop.
Hypothesis Icu : forall i m m', BhvStep.PfkN lp pool oo bcc m m' -> IST i m -> IST i m'.
Hypothesis Xpf : forall i m m', BhvStep.PfrN lp pool oo bcc m m' -> ISTx i m -> ISTx i m'.
Hypothesis Idw : forall i m, IST i m -> DW m.
Hypothesis Xdw : forall i m, ISTx i m -> DW m /\ YP m.
Hypothesis tab_s : forall st l st', In st vm_tab -> v_s st = S0 -> succs st = Some l -> In st' l -> v_s st' = S0.
Hypothesis Rows : forall op, BhvStep.cmd_row_op lp pool oo bcc (fun st m => IST (v_i st) m) (fun st m => ISTx (v_i st) m) QS op.
Theorem sink_run : forall m0 m' st, NonTerWalk.cou lp m0 m' -> Pobjc m0 -> In st vm_tab -> v_s st = S0 -> Vo m0 st -> cur m0 -> XS m0 ->
  (forall m, SurfXf.fr (SlotUpd.PRg pool k0) m0 m -> MarioCouV.tm0 pool k0 m0 m -> DW m -> IST (v_i st) m) ->
  Pobjc m' /\ ObjStep.XR lp bm ls hd pool k0 m'.
Proof using All.
  intros m0 m' st (t & vr & Ev) HP I E V C X Ini.
  assert (Va : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) by (intros id b S; exact (ObjInv.sym_valid lp bm bc oc0 SafeB m0 id b HP S)).
  destruct (MarioCouV.slot_run_t lp H12 Hsq pool bco bcc Hp Hco Hcc k0 Hk0 S0 IST ISTx Icu Xpf (fun i m H => dw_cur m (proj1 (Xdw i m H))) (fun i m H => dw_bw m (Idw i m H)) tab_s Rows
    m0 t m' vr st Ev I E V C Va) as (st' & bF & le & m3 & t3 & le3 & m6 & out & I' & E' & HX & V' & XT & NF & RF & _ & PV).
  { intros m R _ Pm T0. apply Ini; [ exact R | exact T0 | ]. apply (dw_pre m0 m st HP I E V X); [ exact (proj1 R) | | exact Pm ].
    apply (SurfXf.fr_keep _ _ _ _ _ _ _ R C). intros i _ (Eb & _). exact (Npg (eq_sym Eb)). }
  destruct (Xdw _ _ HX) as (D3 & Y3). destruct (dw_tail m3 st' le t3 le3 m6 out D3 I' E' V' Y3 XT) as (P6 & _ & D6).
  assert (NV : ~ SafeB bF). { pose proof HP as ((_ & _ & HM) & _). intros S. exact (NF (mwf_real_safe_valid lp bm bc oc0 SafeB m0 HM _ S)). }
  assert (P7 : Pobjc m').
  { pose proof HP as (_ & Ph & _). pose proof Ph as (_ & _ & _ & (_ & (d & FWF) & _) & _).
    exact (MarioTail.pobj_free lp bm bc oc0 SafeB Hbm Hbc m6 m' bF P6 (PV _ (FfWorld.ff_HC _ _ _ _ FWF) (FfWorld.ff_HS _ _ _ _ FWF)) NV RF). }
  split; [ exact P7 | ]. destruct (ghk m6 D6) as (nb & g & _ & _ & (HPg & _ & (Xg & _)) & HR & Vg).
  apply (ObjStep.xr_tr lp bm bc oc0 SafeB ls hd pool k0 g m' Xg P7); [ | exact Hp ].
  intros la Sl. rewrite <- (SpawnRow.t_rings lp pool bcc la k0 Hp Hcc Sl g m6 (proj1 (proj2 HR)) Vg).
  assert (K : forall id b z, Genv.find_symbol G id = Some b -> ObjWorld.ld32 m' b z = ObjWorld.ld32 m6 b z).
  { intros id b z S. unfold ObjWorld.ld32. rewrite !Interp.CMem.load_eq. destruct RF as (_ & U).
    assert (V6 : Mem.valid_block m6 b) by exact (ObjInv.sym_valid lp bm bc oc0 SafeB m6 id b P6 S).
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V6). intros i _. split; [ exact V6 | ]. intros ->. exact (NF (Va _ _ S)). }
  apply CannonKeep.rings_eq'; [ intros z off _; exact (K _ _ _ Hp) | intros z; exact (K _ _ _ Sl) ].
Qed.
End RUN.
End S.
