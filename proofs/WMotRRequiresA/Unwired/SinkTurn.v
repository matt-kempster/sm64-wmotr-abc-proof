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
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjExit ObjFamily ObjPhase PreKeep PostKeep PostWalk TailRun PollKeep BhvStep ClearKeep StepFree SlotHole ObjAnchor SlotMore FpuFloor NvTab SurfXf EnvSwap ObjFlags.
From SM64.Proofs.WMotRRequiresA Require SpawnRow SinkSwap.
From SM64.Proofs.WMotRRequiresA Require ObjStep.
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
      discriminate Q. intros E. apply (proj2 Pd). rewrite <- E. unfold SF.named. cbn [In app]. auto 10.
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
Definition free_c (a n : Z) : bool := (0 <=? a) && (a + n <=? 608)
  && forallb (fun r => (a + n <=? fst r) || (snd r <=? a)) ([(36, 40); (56, 84); (116, 118); (164, 168); (272, 276); (508, 512); (520, 524)] ++ SlotHole.SPWL).
Lemma dw_store : forall m ch a v m', free_c a (size_chunk ch) = true -> BhvStep.cvok NoP ch v -> Mem.store ch m pool (oo + a) v = Some m' -> DW m -> DW m'.
Proof using All.
  intros m ch a v m' Fr Cv St (nb & L & C & g & HG & HR). pose proof HG as (HP & _).
  pose proof (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ HP Hp) as Vg.
  destruct (ObjRows.gr_st lp pool oo bcc nb g m ch (oo + a) v m' HR Vg St) as (g1 & Sg & HR1 & _).
  assert (Fr2 : 0 <= a /\ a + size_chunk ch <= 608 /\ forall x y, In (x, y) ([(36, 40); (56, 84); (116, 118); (164, 168); (272, 276); (508, 512); (520, 524)] ++ SlotHole.SPWL) -> a + size_chunk ch <= x \/ y <= a).
  { unfold free_c in Fr. apply andb_prop in Fr as (Fr & F2). apply andb_prop in Fr as (F0 & F1). apply Z.leb_le in F0, F1. split; [ exact F0 | split; [ exact F1 | ] ].
    intros x y Hin. pose proof (proj1 (forallb_forall _ _) F2 _ Hin) as Q. cbn [fst snd] in Q. apply orb_prop in Q as [Q | Q]; apply Z.leb_le in Q; auto. }
  destruct Fr2 as (F0 & F1 & F2). clear Fr. unfold SlotHole.SPWL in F2. cbn [app] in F2.
  assert (FF : forall x y, In (x, y) [(36, 40); (56, 84); (116, 118); (164, 168); (272, 276); (508, 512); (520, 524); (4, 20); (96, 108); (118, 136); (160, 172); (244, 248); (276, 288); (304, 312); (324, 328); (332, 336);
     (356, 368); (392, 396); (460, 528); (536, 540); (604, 608); (0, 2); (48, 52)] -> a + size_chunk ch <= x \/ y <= a) by exact F2. clear F2.
  exists nb. split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ St); exact L | split ].
  - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact C | left; exact (ne _ _ _ _ Hco Hp eq_refl) ].
  - exists g1. split; [ | exact HR1 ]. pose proof (size_chunk_pos ch) as Sz.
    assert (K : forall x y i, In (x, y) [(36, 40); (56, 84); (116, 118); (164, 168); (272, 276); (508, 512); (520, 524); (4, 20); (96, 108); (118, 136); (160, 172); (244, 248); (276, 288); (304, 312); (324, 328); (332, 336);
     (356, 368); (392, 396); (460, 528); (536, 540); (604, 608); (0, 2); (48, 52)] -> x <= i < y -> ~ a <= i < a + size_chunk ch) by (intros x y i Hin Hi; destruct (FF x y Hin); lia).
    clear FF. apply (gg_hole (fun i => a <= i < a + size_chunk ch) g g1); [ unfold ObjWorld.OSZ; intros; lia | | | | | | exact HG ].
    + intros x y i Hr Hi. unfold SlotHole.RDn in Hr.
      destruct Hr as [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | Hr]]]]]];
      [ apply (K 56 84) | apply (K 118 136) | apply (K 164 168) | apply (K 272 276) | apply (K 304 312) | apply (K 508 512) | apply (K 520 524) ]; try lia; cbn [In]; auto 30.
    + intros x y i Hr Hi. unfold SlotHole.SPW in Hr.
      destruct Hr as [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | [Hr | Hr]]]]]]]]]]]]]]];
      [ apply (K 4 20) | apply (K 96 108) | apply (K 118 136) | apply (K 160 172) | apply (K 244 248) | apply (K 276 288) | apply (K 304 312) | apply (K 324 328) | apply (K 332 336)
      | apply (K 356 368) | apply (K 392 396) | apply (K 460 528) | apply (K 536 540) | apply (K 604 608) | apply (K 0 2) | apply (K 48 52) ]; try lia; cbn [In]; auto 30.
    + intros i Hi. apply (K 36 40); [ cbn [In]; auto 30 | lia ].
    + intros i Hi. apply (K 116 118); [ cbn [In]; auto 30 | lia ].
    + split; [ | split; [ exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ Sg Cv) | exact (Mem.nextblock_store _ _ _ _ _ _ Sg) ] ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi N. apply N. split; [ reflexivity | lia ].
Qed.

(* the pins of the real script, read in the real memory when the loop has exited: past its first word a splash is at -11000 *)
Definition YP (m : mem) : Prop :=
  (S0 <> ObjWorld.WSPL -> exists f, Mem.load Mfloat32 m pool (oo + O_POSY) = Some (Vsingle f) /\ ObjWorld.low_ok S0 f = true)
  /\ (S0 = ObjWorld.WSPL -> Mem.load Mfloat32 m pool (oo + O_POSY) = Some (ObjWorld.f32z (-11000)))
  /\ exists f, Mem.load Mint32 m pool (oo + 140) = Some (Vint f) /\ Int.and f (ObjWorld.msk S0) = Int.zero.
Lemma yp_pins : forall m st, Vo m st -> v_s st = S0 -> YP m -> ObjWorld.sink_at G pool m k0 /\ ObjWorld.flg_at G pool m k0.
Proof.
  intros m st V E (Y1 & Y2 & Fl). assert (R : forall s, ObjWorld.runs G pool m k0 s = true -> s = S0) by (intros s Rs; rewrite <- E; symmetry; exact (proj1 (ObjStep.runs_Vo lp pool k0 m st s V) Rs)).
  split; [ split | ].
  - intros s Hs N Rs. rewrite (R s Rs) in N |- *. exact (Y1 N).
  - intros Rs. left. exact (Y2 (eq_sym (R _ Rs))).
  - intros s Hs Rs. rewrite (R s Rs). exact Fl.
Qed.
Lemma yp_ld : forall m m1, (forall ch a, a = O_POSY \/ a = 140 -> size_chunk ch = 4 -> Mem.load ch m1 pool (oo + a) = Mem.load ch m pool (oo + a)) -> YP m -> YP m1.
Proof. intros m m1 K. unfold YP. rewrite !K by auto. exact (fun H => H). Qed.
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
  assert (Fl : Int.and f (ObjWorld.msk S0) = Int.zero) by (destruct Y as (_ & _ & f' & L' & Z'); rewrite Lf in L'; injection L' as ->; exact Z').
  pose proof (HU _ _ _ PostWalk.mid_pin (PostKeep.kb_pin_ok f (ObjFlags.msk_moves _ _ Fl))) as U.
  pose proof (PostKeep.pin_step lp H12 Hsq bm Hbm bc oc0 SafeB Hbc Hoc0 scr gsv bco pool bcc k0 Hco Hp Hcc Hk0 Npg Nbp Nbg sd nb XS Tsd Nsk xs_r xsf g g m mC sd HN NV LN KF
    (TailRun.Hol PostWalk.XBp) PostKeep.hol_pin (fun i Hi => or_introl Hi) U) as PS.
  assert (N1 : v_s sd <> ObjWorld.MARIOS) by (intros E; apply (proj2 Pd); rewrite E; unfold SF.named; apply in_or_app; right; unfold ObjWorld.tab_scripts; cbn [In]; auto).
  assert (N2 : v_s sd <> ObjWorld.CANS) by (intros E; apply (proj2 Pd); rewrite E; unfold SF.named; cbn [In app]; auto 10).
  destruct (PS (fun E => False_ind _ (N1 E)) (fun E => False_ind _ (N2 E))) as (Hp2 & HV2 & HX2).
  assert (HK : PostKeep.HOK (TailRun.Hol PostWalk.XBp)) by (intros i Hi; exact (PostKeep.ph_X i (PostKeep.hol_pin i Hi))).
  pose proof (PostKeep.st_gr lp H12 Hsq bm Hbm bc oc0 SafeB Hbc Hoc0 scr gsv bco pool bcc k0 Hco Hp Hcc Hk0 Npg Nbp Nbg sd nb XS Tsd Nsk xs_r xsf g g m mC sd HN NV LN KF _ HK U) as Hgr2.
  assert (KU : forall ch a, (a = O_POSY \/ a = 140) \/ 460 <= a /\ a + size_chunk ch <= 502 -> size_chunk ch <= 4 -> Mem.load ch mC pool (oo + a) = Mem.load ch m pool (oo + a)).
  { intros ch a Ha Sz. apply (TailRun.un_ld pool oo _ m mC ch a U Vm). intros i Hi Hh. pose proof (size_chunk_pos ch). unfold O_POSY, RAW_OFF in Ha.
    pose proof (PostKeep.hol_pin i Hh) as Q. unfold PostKeep.PH, PostWalk.TH, PostWalk.LH in Q. lia. }
  assert (HVC : Vo mC st').
  { destruct V' as ((b & Sb & Lc) & Li & Lk). pose proof (PollKeep.vm_depth st' I') as Dp. split; [ exists b; split; [ exact Sb | ] | split ].
    - unfold ObjWorld.O_CMD in *. rewrite KU; [ exact Lc | right; cbn [size_chunk]; lia | cbn [size_chunk]; lia ].
    - unfold ObjWorld.O_SIDX in *. rewrite KU; [ exact Li | right; cbn [size_chunk]; lia | cbn [size_chunk]; lia ].
    - intros n fr En. pose proof (Lk n fr En) as Q. assert (Hn : (n < List.length (v_k st'))%nat) by (apply nth_error_Some; rewrite En; discriminate).
      assert (KS : Mem.load Mint32 mC pool (oo + ObjWorld.O_STK + 4 * Z.of_nat n) = Mem.load Mint32 m pool (oo + ObjWorld.O_STK + 4 * Z.of_nat n))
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
End S.
