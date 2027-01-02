(* ======================================================================= *)
(* OpSaveFile40OnFull70.v -- 70-TU Operational Proof of `save_file_erase`  *)
(* and `save_file_copy` (discharging `Remaining_2` in `JRBTopAssembly.v`). *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia Classical_Prop.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec OpSaveHwAbi OpEepromHardwareTrace
  OpOutsideSaveCore OpSaveFileRestA OpSaveFileComplete40 OpSaveFileMenu70.
Local Open Scope Z_scope.
(* 1. Trace, `bzero`/`bcopy`/EEPROM, and `alloc`/`free` Frame Combinators *)
Lemma spec_eep_trace_app_inv :
  forall eep0 t1 t2 eep2, spec_eeprom_trace eep0 (t1 ** t2) eep2 ->
    exists eep1, spec_eeprom_trace eep0 t1 eep1 /\ spec_eeprom_trace eep1 t2 eep2.
Proof.
  intros eep0 t1; revert eep0; induction t1 as [| ev r IH]; intros eep0 t2 eep2 H;
    [exists eep0; split; [constructor | exact H] |].
  cbn in H; inv H;
    lazymatch goal with Hr : spec_eeprom_trace _ _ _ |- _ =>
      destruct (IH _ _ _ Hr) as (ep1 & Hr1 & Hr2); exists ep1; split; [constructor; assumption | exact Hr2] end.
Qed.

Lemma spec_eep_apply_write_nth :
  forall bs base eep ofs,
    (if (base <=? ofs) && (ofs <? base + Z.of_nat (List.length bs))
     then nth_error bs (Z.to_nat (ofs - base))
     else None) =
    match (base <=? ofs) && (ofs <? base + Z.of_nat (List.length bs)) with
    | true => Some (spec_eeprom_apply_write eep base bs ofs)
    | false => None end.
Proof.
  induction bs as [| b r IH]; intros base eep ofs; cbn [spec_eeprom_apply_write List.length].
  - replace (base + Z.of_nat 0) with base by lia.
    destruct ((base <=? ofs) && (ofs <? base)) eqn:E; [apply andb_prop in E as [A B]; apply Z.leb_le in A; apply Z.ltb_lt in B; lia | reflexivity].
  - destruct (Z.eqb ofs base) eqn:Eq.
    apply Z.eqb_eq in Eq; subst ofs; replace ((base <=? base) && (base <? base + Z.of_nat (S (List.length r)))) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia); rewrite Z.sub_diag; reflexivity.
    + apply Z.eqb_neq in Eq.
      destruct (Z_le_gt_dec base ofs) as [Hle | Hgt].
      * assert (Hle1 : base + 1 <= ofs) by lia.
        assert (Hlt_eq : (base <? ofs) = true) by (apply Z.ltb_lt; lia).
        replace ((base <=? ofs) && (ofs <? base + Z.of_nat (S (List.length r))))
          with ((base + 1 <=? ofs) && (ofs <? base + 1 + Z.of_nat (List.length r)))
          by (replace (base + 1 + Z.of_nat (List.length r)) with (base + Z.of_nat (S (List.length r))) by lia;
              replace (base <=? ofs) with true by (symmetry; apply Z.leb_le; lia);
              replace (base + 1 <=? ofs) with true by (symmetry; apply Z.leb_le; lia); reflexivity).
        specialize (IH (base + 1) eep ofs).
        destruct ((base + 1 <=? ofs) && (ofs <? base + 1 + Z.of_nat (List.length r))) eqn:Eb; [| reflexivity].
        replace (Z.to_nat (ofs - base)) with (S (Z.to_nat (ofs - (base + 1)))) by lia; cbn [nth_error]; exact IH.
      * replace ((base <=? ofs) && (ofs <? base + Z.of_nat (S (List.length r)))) with false
          by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia); reflexivity.
Qed.

Lemma spec_eep_apply_write_out :
  forall bs base eep ofs, (ofs < base \/ base + Z.of_nat (List.length bs) <= ofs) ->
    spec_eeprom_apply_write eep base bs ofs = eep ofs.
Proof.
  induction bs as [| b r IH]; intros base eep ofs Ho; [reflexivity | cbn [spec_eeprom_apply_write List.length] in *].
  destruct (Z.eqb ofs base) eqn:Eq; [apply Z.eqb_eq in Eq; lia | apply IH; lia].
Qed.

Lemma sf70_eep_write_step :
  forall ge b_save b_sfm b_mmm bm b_pool m0 m m' vargs t vres eep eep' ofs len,
    spec_extcall_abi_ok ge b_save bm b_pool ->
    (exists mq, vargs = [mq; Vint (Int.repr (ofs / 8)); Vptr b_save (Ptrofs.repr ofs); Vint (Int.repr len)]) ->
    0 <= ofs -> ofs mod 8 = 0 -> ofs + len <= 512 -> 0 <= len ->
    external_call (EF_external "osEepromLongWrite"%string sg_eeprom_sf) ge vargs m t vres m' ->
    spec_eeprom_trace eep t eep' ->
    sf70_inv b_save b_sfm b_mmm m0 m eep ->
    m' = m /\ sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros ge b_save b_sfm b_mmm bm b_pool m0 m m' vargs t vres eep eep' ofs len Habi (mq & ->) Hofs Hmod Hhi Hlen Hext Htr Hinv.
  destruct Habi as (_ & _ & _ & _ & _ & Hw & _).
  destruct (Hw _ _ _ _ _ _ Hext) as (mq' & addr & bs0 & os0 & nb0 & st & Heq & -> & -> & Hcase).
  injection Heq as <- <- <- <- <-.
  split; [reflexivity | destruct Hcase as [-> | (bs & Hblen & _ & Hhi' & Hsrc & ->)]; [inv Htr; exact Hinv |]].
  assert (Hdiv : 8 * (ofs / 8) = ofs) by (pose proof (Z.div_mod ofs 8 ltac:(lia)); lia).
  rewrite (Int.unsigned_repr (ofs / 8)) in Hhi' by (pose proof ose_int_bounds as (? & ? & ?); lia).
  rewrite (Ptrofs.unsigned_repr ofs) in Hsrc by (rewrite obj_ptrofs_max_unsigned; lia).
  rewrite (Int.signed_repr len) in Hblen, Hhi' by (pose proof ose_int_bounds as (? & ? & ?); lia).
  inv Htr; [| match goal with Hx : _ /\ _ |- _ => exact (False_ind _ (proj2 Hx eq_refl)) end].
  match goal with Hr : spec_eeprom_trace _ nil _ |- _ => inv Hr end.
  assert (Ebs : forall l1 l2 : list byte, map (fun b => EVint (Int.repr (Byte.unsigned b))) l1 = map (fun b => EVint (Int.repr (Byte.unsigned b))) l2 -> l1 = l2).
  { induction l1 as [| x r1 IH]; intros [| y r2] E; cbn in E; try discriminate; [reflexivity |].
    injection E as E1 E2; f_equal; [| exact (IH _ E2)].
    change (Int.unsigned (Int.repr (Byte.unsigned x)) = Int.unsigned (Int.repr (Byte.unsigned y))) in E1;
    rewrite !Int.unsigned_repr in E1 by (pose proof (Byte.unsigned_range x); pose proof (Byte.unsigned_range y); change Byte.modulus with 256 in *; change Int.max_unsigned with 4294967295; lia).
    rewrite <- (Byte.repr_unsigned x), <- (Byte.repr_unsigned y), E1; reflexivity. }
  match goal with Em : map _ _ = map _ _ |- _ => pose proof (Ebs _ _ Em) as -> end.
  constructor; [exact (sfi_ple _ _ _ _ _ _ Hinv) | exact (sfi_u _ _ _ _ _ _ Hinv) | exact (sfi_st _ _ _ _ _ _ Hinv) | | exact (sfi_noblk _ _ _ _ _ _ Hinv)].
  intros fi cp Hfi Hcp; set (ao := 112 * fi + 56 * cp + 14).
  rewrite (Int.unsigned_repr (ofs / 8)) by (pose proof ose_int_bounds as (? & ? & ?); lia).
  rewrite Hdiv in *.
  pose proof (spec_eep_apply_write_nth bs ofs eep ao) as Hn.
  destruct ((ofs <=? ao) && (ao <? ofs + Z.of_nat (List.length bs))) eqn:Hin.
  - apply andb_prop in Hin as [Hlo Hlt]; apply Z.leb_le in Hlo; apply Z.ltb_lt in Hlt.
    pose proof (Hsrc _ _ Hn) as Hlb.
    replace (ofs + Z.of_nat (Z.to_nat (ao - ofs))) with ao in Hlb by lia.
    pose proof (loadbytes_1_load_mint8unsigned m b_save ao _ Hlb) as Hld.
    destruct (sfi_st _ _ _ _ _ _ Hinv fi cp Hfi Hcp) as (sb & Hld0 & Hz0).
    change (Mem.load Mint8unsigned m b_save ao = Some (Vint sb)) in Hld0; rewrite Hld in Hld0; inv Hld0; exact Hz0.
  - rewrite spec_eep_apply_write_out; [exact (sfi_ep _ _ _ _ _ _ Hinv fi cp Hfi Hcp) |].
    apply andb_false_iff in Hin as [A | B]; [left; apply Z.leb_gt in A; lia | right; apply Z.ltb_ge in B; lia].
Qed.

Lemma sf70_noblk_1byte :
  forall b0 m', (forall b o mv, Mem.loadbytes m' b o 1 = Some [mv] ->
    match mv with Fragment (Vptr bp _) _ _ => bp <> b0 | _ => True end) -> spec_mem_no_blk b0 m'.
Proof.
  intros b0 m' H1 b ofs n bs mv Hlb Hin; destruct (In_nth bs mv Undef Hin) as (k & Hk & <-).
  exact (H1 b (ofs + Z.of_nat k) (nth k bs Undef) (loadbytes_1_extract _ _ _ _ _ _ Hlb Hk)).
Qed.

Lemma sf70_lb1_rev :
  forall P m m' b o mv, Mem.unchanged_on P m m' -> Mem.nextblock m' = Mem.nextblock m -> P b o ->
    Mem.loadbytes m' b o 1 = Some [mv] -> Mem.loadbytes m b o 1 = Some [mv].
Proof.
  intros P m m' b o mv Hu Enb HP Hlb'; pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Hlb') as Hrp'.
  assert (Hvb : Mem.valid_block m b) by (unfold Mem.valid_block; rewrite <- Enb; exact (Mem.perm_valid_block _ _ _ _ _ (Hrp' o ltac:(lia)))).
  assert (Hrp : Mem.range_perm m b o (o + 1) Cur Readable)
    by (intros x Hx; replace x with o by lia; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b o Cur Readable HP Hvb) (Hrp' o ltac:(lia)))).
  destruct (Mem.range_perm_loadbytes _ _ _ _ Hrp) as [bs Hlb].
  assert (H2 : Mem.loadbytes m' b o 1 = Some bs)
    by (eapply Mem.loadbytes_unchanged_on; [exact Hu | intros x Hx; replace x with o by lia; exact HP | exact Hlb]).
  rewrite Hlb' in H2; inv H2; exact Hlb.
Qed.

Lemma sf70_bzero_step :
  forall ge b_save b_sfm b_mmm bm b_pool m0 m m' t vres eep ofs len,
    spec_extcall_abi_ok ge b_save bm b_pool -> 0 <= ofs -> 0 <= len -> ofs + len <= 512 ->
    external_call (EF_external "bzero"%string sg_bzero_hw) ge [Vptr b_save (Ptrofs.repr ofs); Vint (Int.repr len)] m t vres m' ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> t = E0 /\ sf70_inv b_save b_sfm b_mmm m0 m' eep.
Proof.
  intros ge b_save b_sfm b_mmm bm b_pool m0 m m' t vres eep ofs len Habi Hofs Hlen Hhi Hext [Hple Hu Hst Hep Hnb].
  destruct Habi as (Hz & _); destruct (Hz _ _ _ _ _ _ Hext) as (bd & od & ln & Heq & -> & -> & Enb & Huc & Hwr).
  injection Heq as <- <- <-; rewrite (Ptrofs.unsigned_repr ofs) in * by (rewrite obj_ptrofs_max_unsigned; lia).
  rewrite (Int.unsigned_repr len) in * by (pose proof ose_int_bounds as (? & ? & ?); lia).
  split; [reflexivity | constructor].
  - rewrite Enb; exact Hple.
  - eapply Mem.unchanged_on_trans; [exact Hu | eapply Mem.unchanged_on_implies; [exact Huc |]].
    intros b o [[-> [Hl | Hg]] | (H1 & _ & _)]; [right; left; lia | right; right; lia | left; auto].
  - intros fi cp Hfi Hcp; set (ao := 112 * fi + 56 * cp + 14).
    destruct (classic (ofs <= ao < ofs + len)) as [Hin | Hout].
    + exists Int.zero; split; [exact (loadbytes_1_load_mint8unsigned m' b_save ao Byte.zero (Hwr ao Hin)) | apply Int.and_zero_l].
    + destruct (Hst fi cp Hfi Hcp) as (sb & Hld & Hz0); exists sb; split; [| exact Hz0].
      eapply Mem.load_unchanged_on; [exact Huc | intros x Hx; cbn [size_chunk] in Hx; right; lia | exact Hld].
  - exact Hep.
  - intros b0 H0; apply sf70_noblk_1byte; intros b o mv Hlb'.
  destruct (classic (b = b_save /\ ofs <= o < ofs + len)) as [[-> Hin] | Hout];
    [rewrite (Hwr o Hin) in Hlb'; inv Hlb'; exact I
    | eapply (Hnb b0 H0); [exact (sf70_lb1_rev _ _ _ _ o _ Huc Enb ltac:(destruct (peq b b_save) as [-> | Hn]; [right; lia | left; exact Hn]) Hlb') | left; reflexivity]].
Qed.

Lemma sf70_bcopy_step :
  forall ge b_save b_sfm b_mmm bm b_pool m0 m m' t vres eep src dst len,
    spec_extcall_abi_ok ge b_save bm b_pool ->
    0 <= src -> src + len <= 512 -> 0 <= dst -> dst + len <= 512 -> 0 <= len ->
    (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 -> dst <= 112 * fi + 56 * cp + 14 < dst + len ->
       exists f1 c1, 0 <= f1 < 4 /\ 0 <= c1 < 2 /\ 112 * fi + 56 * cp + 14 - dst + src = 112 * f1 + 56 * c1 + 14) ->
    external_call (EF_external "bcopy"%string sg_bcopy_hw) ge
      [Vptr b_save (Ptrofs.repr src); Vptr b_save (Ptrofs.repr dst); Vint (Int.repr len)] m t vres m' ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> t = E0 /\ sf70_inv b_save b_sfm b_mmm m0 m' eep.
Proof.
  intros ge b_save b_sfm b_mmm bm b_pool m0 m m' t vres eep src dst len Habi Hsrc Hshi Hdst Hdhi Hlen Hmap Hext [Hple Hu Hst Hep Hnb].
  destruct Habi as (_ & Hcp_abi & _); destruct (Hcp_abi _ _ _ _ _ _ Hext) as (bs & os & bd & od & ln & Heq & -> & -> & Enb & Huc & Hcp).
  injection Heq as <- <- <- <- <-.
  rewrite (Ptrofs.unsigned_repr src) in * by (rewrite obj_ptrofs_max_unsigned; lia).
  rewrite (Ptrofs.unsigned_repr dst) in * by (rewrite obj_ptrofs_max_unsigned; lia).
  rewrite (Int.unsigned_repr len) in * by (pose proof ose_int_bounds as (? & ? & ?); lia).
  split; [reflexivity | constructor].
  - rewrite Enb; exact Hple.
  - eapply Mem.unchanged_on_trans; [exact Hu | eapply Mem.unchanged_on_implies; [exact Huc |]].
    intros b o [[-> [Hl | Hg]] | (H1 & _ & _)]; [right; left; lia | right; right; lia | left; auto].
  - intros fi cp Hfi Hcp0; set (ao := 112 * fi + 56 * cp + 14).
    destruct (classic (dst <= ao < dst + len)) as [Hin | Hout].
    + destruct (Hmap fi cp Hfi Hcp0 Hin) as (f1 & c1 & Hf1 & Hc1 & Em).
      destruct (Hst f1 c1 Hf1 Hc1) as (sb & Hld1 & Hz1).
      pose proof Hld1 as Hld1_eq.
      apply Mem.load_loadbytes in Hld1 as (bs1 & Hlb1 & Ev1).
      pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb1) as L1; destruct bs1 as [| [| by0 |] [|]]; cbn in L1, Ev1; try lia; try discriminate.
      pose proof (loadbytes_1_load_mint8unsigned _ _ _ _ Hlb1) as Hld1'.
      rewrite Hld1' in Hld1_eq; injection Hld1_eq as Esb.
      exists (Int.repr (Byte.unsigned by0)); split; [| rewrite Esb; exact Hz1].
      pose proof (Hcp (ao - dst) ltac:(lia)) as Hlb2.
      replace (dst + (ao - dst)) with ao in Hlb2 by lia; replace (src + (ao - dst)) with (112 * f1 + 56 * c1 + 14) in Hlb2 by lia.
      cbn [size_chunk] in Hlb1; rewrite Hlb1 in Hlb2; exact (loadbytes_1_load_mint8unsigned _ _ _ _ Hlb2).
    + destruct (Hst fi cp Hfi Hcp0) as (sb & Hld & Hz0); exists sb; split; [| exact Hz0].
      eapply Mem.load_unchanged_on; [exact Huc | intros x Hx; cbn [size_chunk] in Hx; right; lia | exact Hld].
  - exact Hep.
  - intros b0 H0; apply sf70_noblk_1byte; intros b o mv Hlb'.
  destruct (classic (b = b_save /\ dst <= o < dst + len)) as [[-> Hin] | Hout];
    [pose proof (Hcp (o - dst) ltac:(lia)) as Hlb2; replace (dst + (o - dst)) with o in Hlb2 by lia; rewrite Hlb' in Hlb2; eapply (Hnb b0 H0); [exact (eq_sym Hlb2) | left; reflexivity]
    | eapply (Hnb b0 H0); [exact (sf70_lb1_rev _ _ _ _ o _ Huc Enb ltac:(destruct (peq b b_save) as [-> | Hn]; [right; lia | left; exact Hn]) Hlb') | left; reflexivity]].
Qed.

Lemma sf70_alloc_filler_ok :
  forall b_save b_sfm b_mmm m0 m ep b_f m1,
    Mem.valid_block m b_save -> Mem.alloc m 0 4 = (m1, b_f) ->
    sf70_inv b_save b_sfm b_mmm m0 m ep ->
    b_f <> b_save /\ sf70_inv b_save b_sfm b_mmm m0 m1 ep.
Proof.
  intros b_save b_sfm b_mmm m0 m ep b_f m1 Hvb Ha [Hple Hu Hst Hep Hnb].
  assert (Hne : b_f <> b_save) by (pose proof (Mem.fresh_block_alloc _ _ _ _ _ Ha); intros ->; contradiction).
  split; [exact Hne | constructor].
  - rewrite (Mem.nextblock_alloc _ _ _ _ _ Ha); exact (Ple_trans _ _ _ Hple (Ple_succ _)).
  - eapply Mem.unchanged_on_trans; [exact Hu | exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Ha)].
  - intros fi cp Hfi Hcp; destruct (Hst fi cp Hfi Hcp) as (sb & Hld & Hz); exists sb; split; [erewrite Mem.load_alloc_unchanged; [exact Hld | exact Ha | exact Hvb] | exact Hz].
  - exact Hep.
  - intros b0 H0 b o n bs mv Hlb Hin; destruct (peq b b_f) as [-> | Hnb'].
    + rewrite (Mem.loadbytes_alloc_same _ _ _ _ _ Ha _ _ _ _ Hlb Hin); exact I.
    + destruct (In_nth bs mv Undef Hin) as (k & Hk & <-).
      pose proof (loadbytes_1_extract _ _ _ _ _ _ Hlb Hk) as H1.
      pose proof (Mem.loadbytes_range_perm _ _ _ _ _ H1 (o + Z.of_nat k) ltac:(lia)) as Hp.
      pose proof (Mem.perm_alloc_4 _ _ _ _ _ Ha _ _ _ _ Hp Hnb') as Hp0.
      assert (Hvb0 : Mem.valid_block m b) by (exact (Mem.perm_valid_block _ _ _ _ _ Hp0)).
      assert (Hrp0 : Mem.range_perm m b (o + Z.of_nat k) (o + Z.of_nat k + 1) Cur Readable)
        by (intros x Hx; replace x with (o + Z.of_nat k) by lia; exact Hp0).
      destruct (Mem.range_perm_loadbytes _ _ _ _ Hrp0) as [bs0 Hlb0].
      assert (Heq : Mem.loadbytes m1 b (o + Z.of_nat k) 1 = Some bs0)
        by (eapply Mem.loadbytes_unchanged_on; [exact (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha) | intros ? _; exact I | exact Hlb0]).
      rewrite H1 in Heq; inv Heq; exact (Hnb b0 H0 _ _ _ _ _ Hlb0 (or_introl eq_refl)).
Qed.

Lemma sf70_free_filler_ok :
  forall b_save b_sfm b_mmm m0 m m' ep b_f,
    ~ Mem.valid_block m0 b_f -> b_f <> b_save -> Mem.free m b_f 0 4 = Some m' ->
    sf70_inv b_save b_sfm b_mmm m0 m ep -> sf70_inv b_save b_sfm b_mmm m0 m' ep.
Proof.
  intros b_save b_sfm b_mmm m0 m m' ep b_f Hnf Hne Hf [Hple Hu Hst Hep Hnb].
  constructor.
  - rewrite (Mem.nextblock_free _ _ _ _ _ Hf); exact Hple.
  - constructor; [rewrite (Mem.nextblock_free _ _ _ _ _ Hf); exact (Mem.unchanged_on_nextblock _ _ _ Hu) | |].
    + intros b o k p HP Hvb; split; intro Hp.
      * exact (Mem.perm_free_1 _ _ _ _ _ Hf b o k p (or_introl (fun E => Hnf (eq_ind b (Mem.valid_block m0) Hvb b_f E))) (proj1 (Mem.unchanged_on_perm _ _ _ Hu b o k p HP Hvb) Hp)).
      * exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b o k p HP Hvb) (Mem.perm_free_3 _ _ _ _ _ Hf b o k p Hp)).
    + intros b o HP Hrp.
      rewrite (Mem.unchanged_on_contents _ _ _ (Mem.free_unchanged_on (fun b1 _ => b1 <> b_f) _ _ _ _ _ Hf (fun _ _ E => E eq_refl)) b o
                 (fun E => Hnf (eq_ind b (Mem.valid_block m0) (Mem.perm_valid_block _ _ _ _ _ Hrp) b_f E))
                 (proj1 (Mem.unchanged_on_perm _ _ _ Hu b o Cur Readable HP (Mem.perm_valid_block _ _ _ _ _ Hrp)) Hrp)).
      exact (Mem.unchanged_on_contents _ _ _ Hu b o HP Hrp).
  - intros fi cp Hfi Hcp; destruct (Hst fi cp Hfi Hcp) as (sb & Hld & Hz); exists sb; split;
      [erewrite Mem.load_free; [exact Hld | exact Hf | left; exact (not_eq_sym Hne)] | exact Hz].
  - exact Hep.
  - intros b0 H0 b o n bs mv Hlb Hin; exact (Hnb b0 H0 _ _ _ _ _ (Mem.loadbytes_free_2 _ _ _ _ _ Hf _ _ _ _ Hlb) Hin).
Qed.

(* 2. Save-File Helpers on `jrb_linked_full_70`: `add_sig`, `coin_ages`, `write_eeprom` *)
Local Ltac sf_nl := lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H; try (lazymatch goal with E : typeof _ = Tunion _ _ |- _ => cbn [typeof] in E; discriminate E end) end.
Local Ltac sf_nb := lazymatch goal with H : eval_expr _ _ _ _ _ _ |- _ => inv H; [| sf_nl] end.
Local Ltac sf_dr := lazymatch goal with H : deref_loc _ _ _ _ _ _ |- _ =>
  inv H; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.

Lemma sf70_eval_files_ptr :
  forall ge le m b_save fi k v, cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    le ! save_file._fileIndex = Some (Vint (Int.repr fi)) -> 0 <= fi < 4 -> 0 <= k < 2 ->
    eval_expr ge empty_env le m
      (Ebinop Oadd (Ederef (Ebinop Oadd
        (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files
          (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
        (Etempvar save_file._fileIndex tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
        (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr k) tint) (tptr (Tstruct save_file._SaveFile noattr))) v ->
    v = Vptr b_save (Ptrofs.repr (112 * fi + 56 * k)).
Proof.
  intros ge le m b_save fi k v (sb & sf & _ & _ & Hsb & Hsf & _ & _ & _ & _ & _ & _ & Hsf_sz & _ & _ & Hff & _) Hsv Hfi Hf Hk He.
  inv He; [| sf_nl].
  lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr k) _) _ |- _ => inv Hc; [| sf_nl] end.
  lazymatch goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hd; sf_dr; sf_nl end.
  lazymatch goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv Ha; [| sf_nl] end.
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv Ht; [match goal with E : _ ! save_file._fileIndex = Some _ |- _ => rewrite Hfi in E; inv E end | sf_nl] end.
  lazymatch goal with Hf0 : eval_expr _ _ _ _ (Efield _ save_file._files _) _ |- _ => inv Hf0; sf_dr; sf_nl end.
  lazymatch goal with Hv : eval_expr _ _ _ _ (Evar save_file._gSaveBuffer _) _ |- _ => inv Hv; sf_dr; sf_nl end.
  all: unfold empty_env in *; try (rewrite PTree.gempty in *; discriminate).
  all: repeat match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
  all: repeat match goal with H : Genv.find_symbol _ _ = Some _ |- _ => first [ constr_eq H Hsv; fail | rewrite Hsv in H; inv H ] end.
  all: repeat match goal with H : (genv_cenv _) ! _ = Some _ |- _ => first [ constr_eq H Hsb; fail | constr_eq H Hsf; fail | (rewrite Hsb in H || rewrite Hsf in H); inv H ] end.
  all: repeat match goal with H : field_offset _ _ _ = _ |- _ => first [ constr_eq H Hff; fail | rewrite Hff in H; inv H ] end.
  all: repeat match goal with H : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof] in H; rewrite ?obj_ptr64_false, ?Hsf, ?Hsf_sz in H; cbn in H; inv H end.
  all: cbn [sizeof] in Hsf_sz; rewrite ?Hsf, ?Hsf_sz.
  all: f_equal; unfold Ptrofs.of_ints, Ptrofs.mul; rewrite !Int.signed_repr by (pose proof ose_int_bounds as (? & ? & ?); lia);
    rewrite ?Ptrofs.add_zero_l, ?Ptrofs.add_zero; repeat (rewrite Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia));
    rewrite !ose_ptrofs_add_repr; f_equal; lia.
Qed.

Lemma sf70_eval_menu_ptr :
  forall ge le m b_save k v, cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    0 <= k < 2 ->
    eval_expr ge empty_env le m
      (Ebinop Oadd (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._menuData
        (tarray (Tstruct save_file._MainMenuSaveData noattr) 2)) (Econst_int (Int.repr k) tint) (tptr (Tstruct save_file._MainMenuSaveData noattr))) v ->
    v = Vptr b_save (Ptrofs.repr (448 + 32 * k)).
Proof.
  intros ge le m b_save k v (sb & _ & mm & _ & Hsb & _ & Hmm & _ & _ & _ & _ & _ & _ & Hmm_sz & _ & _ & Hfm & _) Hsv Hk He.
  inv He; [| sf_nl].
  lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr k) _) _ |- _ => inv Hc; [| sf_nl] end.
  lazymatch goal with Hf0 : eval_expr _ _ _ _ (Efield _ save_file._menuData _) _ |- _ => inv Hf0; sf_dr; sf_nl end.
  lazymatch goal with Hv : eval_expr _ _ _ _ (Evar save_file._gSaveBuffer _) _ |- _ => inv Hv; sf_dr; sf_nl end.
  all: unfold empty_env in *; try (rewrite PTree.gempty in *; discriminate).
  all: repeat match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
  all: repeat match goal with H : Genv.find_symbol _ _ = Some _ |- _ => first [ constr_eq H Hsv; fail | rewrite Hsv in H; inv H ] end.
  all: repeat match goal with H : (genv_cenv _) ! _ = Some _ |- _ => first [ constr_eq H Hsb; fail | constr_eq H Hmm; fail | (rewrite Hsb in H || rewrite Hmm in H); inv H ] end.
  all: repeat match goal with H : field_offset _ _ _ = _ |- _ => first [ constr_eq H Hfm; fail | rewrite Hfm in H; inv H ] end.
  all: repeat match goal with H : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof] in H; rewrite ?obj_ptr64_false, ?Hmm, ?Hmm_sz in H; cbn in H; inv H end.
  all: cbn [sizeof] in Hmm_sz; rewrite ?Hmm, ?Hmm_sz.
  all: f_equal; unfold Ptrofs.of_ints, Ptrofs.mul; rewrite !Int.signed_repr by (pose proof ose_int_bounds as (? & ? & ?); lia);
    rewrite ?Ptrofs.add_zero_l, ?Ptrofs.add_zero; repeat (rewrite Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia));
    rewrite !ose_ptrofs_add_repr; f_equal; lia.
Qed.


Lemma sf70_load_unchanged_both :
  forall b_save b_sfm b_mmm m0 m ep ch b ofs,
    sf70_inv b_save b_sfm b_mmm m0 m ep ->
    b <> b_save -> b <> b_sfm -> b <> b_mmm -> Mem.valid_block m0 b ->
    Mem.load ch m b ofs = Mem.load ch m0 b ofs.
Proof.
  intros b_save b_sfm b_mmm m0 m ep ch b ofs [_ Hu _ _ _] H1 H2 H3 Hvb.
  assert (HP : forall x, (b = b_save /\ (x < 0 \/ 512 <= x)) \/ (b <> b_save /\ b <> b_sfm /\ b <> b_mmm))
    by (intro x; right; auto).
  destruct (Mem.load ch m0 b ofs) as [v|] eqn:E0;
    [eapply Mem.load_unchanged_on; [exact Hu | intros x _; exact (HP x) | exact E0] |].
  destruct (Mem.load ch m b ofs) as [v|] eqn:E1; [| reflexivity].
  pose proof (Mem.load_valid_access _ _ _ _ _ E1) as [Hrp Hal].
  assert (Hva : Mem.valid_access m0 ch b ofs Readable)
    by (split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable (HP x) Hvb) (Hrp x Hx)) | exact Hal]).
  destruct (Mem.valid_access_load _ _ _ _ Hva) as [v0 E0']. rewrite E0 in E0'; discriminate.
Qed.

Lemma op_full70_add_save_block_signature :
  forall lp b_save b_sfm b_mmm m0 m m' ofs sz mag t vres eep,
    jrb_linked_full_70 lp -> b_sfm <> b_save -> b_mmm <> b_save ->
    0 <= ofs -> 4 <= sz <= 64 -> ofs + sz <= 512 ->
    (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 -> 112 * fi + 56 * cp + 14 < ofs + sz - 4 \/ ofs + sz <= 112 * fi + 56 * cp + 14) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_add_save_block_signature)
      [Vptr b_save (Ptrofs.repr ofs); Vint (Int.repr sz); Vint mag] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> t = E0 /\ sf70_inv b_save b_sfm b_mmm m0 m' eep.
Proof.
  intros lp b_save b_sfm b_mmm m0 m m' ofs sz mag t vres eep H70 Hsfm Hmmm Hofs Hsz Hhi Hdisj Hfc Hinv.
  destruct (jrb_full70_has_save_cenv lp H70) as (_ & _ & _ & sg & _ & _ & _ & Hsg & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hf_mag & Hf_chk).
  pose proof (jrb_full70_resolves_save_fn lp save_file._calc_checksum save_file.f_calc_checksum H70 ltac:(vm_compute; reflexivity)) as (bc & Hsc & Hfc_p).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_add_save_block_signature _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  cbn [fn_body save_file.f_add_save_block_signature] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hs_sig & Hr1) | [Hne Hs_sig]]; [| destruct (exec_set_inv Hs_sig) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs_sig) as (vsig & Hvsig & -> & -> & -> & _).
  assert (Hsv : vsig = Vptr b_save (Ptrofs.repr (ofs + sz - 4))).
  { inv Hvsig; [| sf_nl].
    lazymatch goal with H : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv H; [| sf_nl] end.
    lazymatch goal with H : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv H; [| sf_nl] end.
    lazymatch goal with H : eval_expr _ _ _ _ (Etempvar save_file._size _) _ |- _ => inv H; [lazymatch goal with E : _ ! save_file._size = Some _ |- _ => cbn in E; injection E as <- end | sf_nl] end.
    lazymatch goal with H : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ => inv H; [| sf_nl] end.
    lazymatch goal with H : eval_expr _ _ _ _ (Ecast (Etempvar save_file._buffer _) _) _ |- _ => inv H; [| sf_nl];
      lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar save_file._buffer _) _ |- _ => inv H2; [lazymatch goal with E : _ ! save_file._buffer = Some _ |- _ => cbn in E; injection E as <- end | sf_nl] end end.
    lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hs; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs; rewrite ?obj_ptr64_false in Hs; cbn in Hs; inv Hs end.
    lazymatch goal with Hc : sem_cast (Vptr b_save _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; inv Hc end.
    lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof tuchar] in Hs; rewrite ?obj_ptr64_false in Hs; inv Hs end.
    lazymatch goal with Hc : sem_cast (Vptr b_save _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; inv Hc end.
    f_equal; unfold Ptrofs.of_ints; rewrite Int.sub_signed, (Int.signed_repr sz), (Int.signed_repr 4), (Int.signed_repr (sz - 4)) by (pose proof ose_int_bounds as (? & ? & ?); lia);
      rewrite Ptrofs.mul_commut, Ptrofs.mul_one, ose_ptrofs_add_repr; f_equal; lia. }
  subst vsig.
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & -> & Ha1 & Hr2) | [Hne Ha1]]; [| destruct (exec_assign_inv Ha1) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_assign_inv Ha1) as (b1 & o1 & bf1 & ? & v1 & Hl1 & He1 & Hsc1 & Has1 & -> & -> & _).
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & -> & Hc & Ha2) | [Hne Hc]]; [| destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_inv Hc) as (? & ? & ? & vf & ? & fd & vr & _ & Haf & _ & Hff & _ & Hfcc & -> & _).
  destruct (exec_assign_inv Ha2) as (b2 & o2 & bf2 & ? & v2 & Hl2 & He2 & Hsc2 & Has2 & -> & -> & _).
  pose proof (ose_call_resolve_lp (ex_intro _ bc (conj Hsc Hfc_p)) Haf Hff) as ->.
  destruct (op_full70_calc_checksum _ _ _ _ _ _ H70 Hfcc) as (-> & -> & _).
  assert (Hstep : forall leX mx my fld fo bX oX bfX vX,
    leX ! save_file._sig = Some (Vptr b_save (Ptrofs.repr (ofs + sz - 4))) ->
    field_offset (genv_cenv (globalenv lp)) fld (co_members sg) = OK (fo, Full) -> (fo = 0 \/ fo = 2) ->
    eval_lvalue (globalenv lp) empty_env leX mx (Efield (Ederef (Etempvar save_file._sig (tptr (Tstruct save_file._SaveBlockSignature noattr)))
      (Tstruct save_file._SaveBlockSignature noattr)) fld tushort) bX oX bfX ->
    assign_loc (globalenv lp) tushort mx bX oX bfX vX my ->
    (match vX with Vptr _ _ => False | _ => True end) ->
    sf70_inv b_save b_sfm b_mmm m0 mx eep -> sf70_inv b_save b_sfm b_mmm m0 my eep).
  { clear H70; intros leX mx my fld fo bX oX bfX vX Hsl Hfo Hfr HlX HaX HnvX HiX.
    inv HlX; [| lazymatch goal with Et : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Et; discriminate Et end].
    lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; sf_dr; sf_nl end.
    lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._sig _) _ |- _ => inv Ht; [lazymatch goal with E : _ ! save_file._sig = Some _ |- _ => rewrite Hsl in E; injection E as <- end | sf_nl] end.
    lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; inv Et | Et : Tstruct _ _ = Tstruct _ _ |- _ => inv Et | |- _ => idtac end.
    lazymatch goal with Eg : (genv_cenv _) ! save_file._SaveBlockSignature = Some _ |- _ => rewrite Hsg in Eg; inv Eg end.
    lazymatch goal with Ef : field_offset _ _ _ = OK _ |- _ => rewrite Hfo in Ef; inv Ef end.
    eapply sf70_assign_int_step; try eassumption; [reflexivity | left].
    rewrite ose_ptrofs_add_repr, Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia).
    cbn [size_chunk]; split; [reflexivity | split; [lia | split; [lia | intros fi cp Hf Hcp; specialize (Hdisj fi cp Hf Hcp); unfold eep_jrb_star3_ofs; lia]]]. }
  assert (Hnv1 : match v1 with Vptr _ _ => False | _ => True end) by (exact (sem_cast_int_no_ptr _ _ _ _ Hsc1)).
  assert (Hnv2 : match v2 with Vptr _ _ => False | _ => True end) by (exact (sem_cast_int_no_ptr _ _ _ _ Hsc2)).
  split; [cbn; reflexivity |].
  eapply (Hstep _ m2 m' save_file._chksum 2 b2 o2 bf2 v2); [| exact Hf_chk | right; reflexivity | | exact Has2 | exact Hnv2 |].
  2: exact Hl2. 1: cbn [set_opttemp]; rewrite PTree.gso by discriminate; apply PTree.gss.
  eapply (Hstep _ m m2 save_file._magic 0 b1 o1 bf1 v1); [| exact Hf_mag | left; reflexivity | | exact Has1 | exact Hnv1 | exact Hinv].
  2: exact Hl1. 1: apply PTree.gss.
Qed.
