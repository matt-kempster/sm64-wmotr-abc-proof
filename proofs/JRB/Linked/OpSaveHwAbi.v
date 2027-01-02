(* ======================================================================= *)
(* OpSaveHwAbi.v -- Plain Hardware ABI & Byte-Level Preservation Lemmas    *)
(* for `save_file.prog` (`bzero`, `bcopy`, `osEepromLongRead`,             *)
(* `osEepromLongWrite`), with ZERO Star-3-preservation axiom (`#378` #1).  *)
(*                                                                         *)
(* NOTE on CompCert 3.15 signature: `save_file.v` declares param 2 (`u8    *)
(* address`) of `osEepromLong{Read,Write}` with `AST.Xint8unsigned` (not   *)
(* `AST.Xint` as in `OpEepromHardwareTrace.hw_osEepromLong*_abi`). Here    *)
(* `sg_eeprom_sf` matches `save_file.v` verbatim while reusing             *)
(* `OpEepromHardwareTrace.{eep_trace, eep_jrb_star3_bit0,                  *)
(* ram_all4_jrb_star3_bit0, osEepromLongRead_hw_preserves_ram_star3_bit0,  *)
(* eep_write_aligned_preserves_star3_bit0}`.                               *)
(* ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`, ZERO `Abort`.   *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.

From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBTopSpec OpSaveChainAndFraming OpEepromHardwareTrace.

Local Open Scope Z_scope.

Lemma evint_bytes_inj :
  forall bs1 bs2, evint_bytes bs1 = evint_bytes bs2 -> bs1 = bs2.
Proof.
  induction bs1 as [| b1 r1 IH]; intros [| b2 r2] Heq; unfold evint_bytes in Heq; cbn in Heq; try discriminate; [reflexivity |].
  injection Heq as H1 H2; f_equal; [| exact (IH r2 H2)].
  pose proof (Byte.unsigned_range b1); pose proof (Byte.unsigned_range b2); change Byte.modulus with 256 in *.
  change (Int.unsigned (Int.repr (Byte.unsigned b1)) = Int.unsigned (Int.repr (Byte.unsigned b2))) in H1.
  rewrite !Int.unsigned_repr in H1 by (change Int.max_unsigned with 4294967295; lia).
  rewrite <- (Byte.repr_unsigned b1), <- (Byte.repr_unsigned b2), H1; reflexivity.
Qed.

Lemma eep_trace_app_inv :
  forall eep1 t1 t2 eep3,
    eep_trace eep1 (t1 ** t2) eep3 ->
    exists eep2, eep_trace eep1 t1 eep2 /\ eep_trace eep2 t2 eep3.
Proof.
  intros eep1 t1; generalize dependent eep1; induction t1 as [| ev r IH]; intros eep1 t2 eep3 Htr;
    [exists eep1; split; [constructor 1 | exact Htr] |].
  cbn in Htr; inv Htr;
    [ destruct (IH _ _ _ ltac:(eassumption)) as (eep2 & Ht1 & Ht2); exists eep2; split; [constructor 2; assumption | exact Ht2]
    | destruct (IH _ _ _ ltac:(eassumption)) as (eep2 & Ht1 & Ht2); exists eep2; split; [constructor 3; assumption | exact Ht2]
    | destruct (IH _ _ _ ltac:(eassumption)) as (eep2 & Ht1 & Ht2); exists eep2; split; [constructor 4; assumption | exact Ht2] ].
Qed.

Lemma ram_all4_iff_spec_all4 :
  forall b_save m,
    ram_all4_jrb_star3_bit0 b_save m <-> JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m.
Proof.
  intros b_save m; split; intros H fi cp Hfi Hcp; exact (H fi cp Hfi Hcp).
Qed.

Lemma ram_all4_unchanged_on :
  forall b_save m m',
    Mem.unchanged_on (fun b o => b = b_save /\ exists fi cp, 0 <= fi < 4 /\ 0 <= cp < 2 /\ o = eep_jrb_star3_ofs fi cp) m m' ->
    ram_all4_jrb_star3_bit0 b_save m ->
    ram_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros b_save m m' Hu H0 fi cp Hfi Hcp; destruct (H0 fi cp Hfi Hcp) as (sb & Hld & Hb).
  exists sb; split; [| exact Hb].
  eapply Mem.load_unchanged_on; [exact Hu | intros o Ho; cbn [size_chunk] in Ho; split; [reflexivity | exists fi, cp; repeat split; lia] | exact Hld].
Qed.

Lemma mem_no_blk_ptr_from_1byte :
  forall b0 m',
    (forall b o mv, Mem.loadbytes m' b o 1 = Some [mv] -> memval_no_blk b0 mv) ->
    mem_no_blk_ptr b0 m'.
Proof.
  intros b0 m' H1 b ofs n bytes mv Hlb Hin.
  destruct (In_nth bytes mv Undef Hin) as (k & Hk & <-).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
  assert (Hlb1 : Mem.loadbytes m' b ofs (Z.of_nat k + (n - Z.of_nat k)) = Some bytes)
    by (replace (Z.of_nat k + (n - Z.of_nat k)) with n by lia; exact Hlb).
  destruct (Mem.loadbytes_split _ _ _ (Z.of_nat k) (n - Z.of_nat k) _ Hlb1 ltac:(lia) ltac:(lia))
    as (b1 & b2 & Hb1 & Hb2 & Ecat).
  assert (Hb2' : Mem.loadbytes m' b (ofs + Z.of_nat k) (1 + (n - Z.of_nat k - 1)) = Some b2)
    by (replace (1 + (n - Z.of_nat k - 1)) with (n - Z.of_nat k) by lia; exact Hb2).
  destruct (Mem.loadbytes_split _ _ _ 1 (n - Z.of_nat k - 1) _ Hb2' ltac:(lia) ltac:(lia))
    as (bm & b3 & Hbm & _ & Ecat2).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as L1.
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hbm) as Lm.
  destruct bm as [| m0 [|]]; cbn in Lm; try lia.
  assert (Em0 : nth k bytes Undef = m0).
  { rewrite Ecat, Ecat2, app_nth2 by lia; replace (k - List.length b1)%nat with 0%nat by lia; reflexivity. }
  rewrite Em0; eapply H1; exact Hbm.
Qed.

Lemma loadbytes_1_unchanged_rev :
  forall P m m' b o mv,
    Mem.unchanged_on P m m' ->
    Mem.nextblock m' = Mem.nextblock m ->
    P b o ->
    Mem.loadbytes m' b o 1 = Some [mv] ->
    Mem.loadbytes m b o 1 = Some [mv].
Proof.
  intros P m m' b o mv Hu Enb HP Hlb'.
  assert (Hrp' : Mem.range_perm m' b o (o + 1) Cur Readable) by (eapply Mem.loadbytes_range_perm; exact Hlb').
  assert (Hvb : Mem.valid_block m b)
    by (unfold Mem.valid_block; rewrite <- Enb; eapply Mem.perm_valid_block; exact (Hrp' o ltac:(lia))).
  assert (Hrp : Mem.range_perm m b o (o + 1) Cur Readable)
    by (intros x Hx; replace x with o by lia; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b o Cur Readable HP Hvb) (Hrp' o ltac:(lia)))).
  destruct (Mem.range_perm_loadbytes _ _ _ _ Hrp) as [bs Hlb].
  assert (Hlb2 : Mem.loadbytes m' b o 1 = Some bs)
    by (eapply Mem.loadbytes_unchanged_on; [exact Hu | intros x Hx; replace x with o by lia; exact HP | exact Hlb]).
  rewrite Hlb' in Hlb2; inv Hlb2; exact Hlb.
Qed.

Definition sg_bzero_hw : signature := mksignature [AST.Xptr; AST.Xint] AST.Xvoid cc_default.
Definition sg_bcopy_hw : signature := mksignature [AST.Xptr; AST.Xptr; AST.Xint] AST.Xvoid cc_default.
Definition sg_eeprom_sf : signature := mksignature [AST.Xptr; AST.Xint8unsigned; AST.Xptr; AST.Xint] AST.Xint cc_default.

(** Plain hardware `osEepromLongRead` / `osEepromLongWrite` ABIs matching
    `save_file.v`'s exact `AST.Xint8unsigned` signature. Purely local DMA/trace
    contracts (NO quantifier over `eep`, NO Star-3-preservation axiom!):
    hardware EEPROM consistency lives solely in `eep_trace eep t eep'`. *)
Definition hw_osEepromLongRead_abi_sf (ge : genv) (b_save : block) : Prop :=
  forall b_os vargs m t vres m',
    Genv.find_symbol ge save_file._osEepromLongRead = Some b_os ->
    eval_funcall function_entry2 ge m
      (External (EF_external "osEepromLongRead" sg_eeprom_sf)
         [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default)
      vargs t m' vres ->
    (exists st_ret, vres = Vint st_ret) /\
    Mem.nextblock m' = Mem.nextblock m /\
    ((m' = m /\ t = E0) \/
     (exists b_q addr ofs vsz bs st,
        vargs = [Vptr b_q Ptrofs.zero; Vint addr; Vptr b_save ofs; vsz] /\
        t = Event_syscall "osEepromLongRead" (EVint addr :: evint_bytes bs) (EVint st) :: nil /\
        Mem.unchanged_on (fun b o =>
                            b <> b_save \/
                            o < 8 * Int.unsigned addr \/
                            8 * Int.unsigned addr + Z.of_nat (List.length bs) <= o) m m' /\
        (forall i : nat,
           (i < List.length bs)%nat ->
           Mem.loadbytes m' b_save (8 * Int.unsigned addr + Z.of_nat i) 1 =
             Some [Byte (nth i bs Byte.zero)]))).

Definition hw_osEepromLongWrite_abi_sf (ge : genv) (b_save : block) : Prop :=
  forall b_os vargs m t vres m',
    Genv.find_symbol ge save_file._osEepromLongWrite = Some b_os ->
    eval_funcall function_entry2 ge m
      (External (EF_external "osEepromLongWrite" sg_eeprom_sf)
         [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default)
      vargs t m' vres ->
    (exists st_ret, vres = Vint st_ret) /\
    m' = m /\
    (t = E0 \/
     exists b_q addr ofs vsz bs st,
       vargs = [Vptr b_q Ptrofs.zero; Vint addr; Vptr b_save ofs; vsz] /\
       t = Event_syscall "osEepromLongWrite" (EVint addr :: evint_bytes bs) (EVint st) :: nil /\
       (forall i : nat,
          (i < List.length bs)%nat ->
          Mem.loadbytes m b_save (8 * Int.unsigned addr + Z.of_nat i) 1 =
            Some [Byte (nth i bs Byte.zero)])).

Definition hw_bzero_abi (ge : genv) : Prop :=
  forall vargs m t vres m',
    external_call (EF_external "bzero" sg_bzero_hw) ge vargs m t vres m' ->
    exists b_d o_d n,
      vargs = [Vptr b_d o_d; Vint n] /\
      t = E0 /\ vres = Vundef /\ Mem.nextblock m' = Mem.nextblock m /\
      Mem.unchanged_on (fun b o => b <> b_d \/ o < Ptrofs.unsigned o_d \/ Ptrofs.unsigned o_d + Int.unsigned n <= o) m m' /\
      (forall o, Ptrofs.unsigned o_d <= o < Ptrofs.unsigned o_d + Int.unsigned n ->
         Mem.loadbytes m' b_d o 1 = Some [Byte Byte.zero]).

Definition hw_bcopy_abi (ge : genv) : Prop :=
  forall vargs m t vres m',
    external_call (EF_external "bcopy" sg_bcopy_hw) ge vargs m t vres m' ->
    exists b_s o_s b_d o_d n,
      vargs = [Vptr b_s o_s; Vptr b_d o_d; Vint n] /\
      t = E0 /\ vres = Vundef /\ Mem.nextblock m' = Mem.nextblock m /\
      Mem.unchanged_on (fun b o => b <> b_d \/ o < Ptrofs.unsigned o_d \/ Ptrofs.unsigned o_d + Int.unsigned n <= o) m m' /\
      (forall i, 0 <= i < Int.unsigned n ->
         Mem.loadbytes m' b_d (Ptrofs.unsigned o_d + i) 1 = Mem.loadbytes m b_s (Ptrofs.unsigned o_s + i) 1).

Record hw_save_extcall_abi (ge : genv) (b_save : block) : Prop := {
  hs_bzero : hw_bzero_abi ge;
  hs_bcopy : hw_bcopy_abi ge;
  hs_eep_read : hw_osEepromLongRead_abi_sf ge b_save;
  hs_eep_write : hw_osEepromLongWrite_abi_sf ge b_save
}.

(** ANY `bzero` preserves `ram_all4_jrb_star3_bit0`, `mem_no_blk_ptr b0`, and `Mem.valid_block`. *)
Theorem hw_bzero_preserves_ram_and_noblk :
  forall ge b_save b_d o_d n m t vres m',
    hw_bzero_abi ge ->
    external_call (EF_external "bzero" sg_bzero_hw) ge [Vptr b_d o_d; Vint n] m t vres m' ->
    ram_all4_jrb_star3_bit0 b_save m ->
    t = E0 /\ vres = Vundef /\ Mem.nextblock m' = Mem.nextblock m /\
    ram_all4_jrb_star3_bit0 b_save m' /\
    (forall b0, mem_no_blk_ptr b0 m -> mem_no_blk_ptr b0 m') /\
    Mem.unchanged_on (fun b o => b <> b_d \/ o < Ptrofs.unsigned o_d \/ Ptrofs.unsigned o_d + Int.unsigned n <= o) m m'.
Proof.
  intros ge b_save b_d o_d n m t vres m' Hbz Hec Hram.
  destruct (Hbz _ _ _ _ _ Hec) as (b_d' & o_d' & n' & Eargs & Ht & Hvr & Enb & Hu & Hz);
    inversion Eargs; clear Eargs; subst b_d' o_d' n'.
  split; [exact Ht | split; [exact Hvr | split; [exact Enb | split; [| split; [| exact Hu]]]]].
  - intros fi cp Hfi Hcp; set (o := eep_jrb_star3_ofs fi cp).
    destruct (peq b_save b_d) as [-> | Hne].
    + destruct (Z_le_gt_dec (Ptrofs.unsigned o_d) o) as [Hlo | Hlo];
        [destruct (Z_lt_ge_dec o (Ptrofs.unsigned o_d + Int.unsigned n)) as [Hhi | Hhi] |].
      * exists (Int.repr (Byte.unsigned Byte.zero)); split;
          [exact (loadbytes_1_load_mint8unsigned m' b_d o Byte.zero (Hz o (conj Hlo Hhi))) | vm_compute; reflexivity].
      * destruct (Hram fi cp Hfi Hcp) as (sb & Hld & Hb); exists sb; split; [| exact Hb].
        eapply Mem.load_unchanged_on; [exact Hu | intros x Hx; cbn [size_chunk] in Hx; right; right; lia | exact Hld].
      * destruct (Hram fi cp Hfi Hcp) as (sb & Hld & Hb); exists sb; split; [| exact Hb].
        eapply Mem.load_unchanged_on; [exact Hu | intros x Hx; cbn [size_chunk] in Hx; right; left; lia | exact Hld].
    + destruct (Hram fi cp Hfi Hcp) as (sb & Hld & Hb); exists sb; split; [| exact Hb].
      eapply Mem.load_unchanged_on; [exact Hu | intros x _; left; exact Hne | exact Hld].
  - intros b0 Hnb; apply mem_no_blk_ptr_from_1byte; intros b o mv Hlb'.
    destruct (peq b b_d) as [-> | Hne];
      [destruct (Z_le_gt_dec (Ptrofs.unsigned o_d) o) as [Hlo | Hlo];
        [destruct (Z_lt_ge_dec o (Ptrofs.unsigned o_d + Int.unsigned n)) as [Hhi | Hhi] |] |];
      try (eapply Hnb; [eapply loadbytes_1_unchanged_rev; [exact Hu | exact Enb | | exact Hlb'] | left; reflexivity];
           first [left; exact Hne | right; left; lia | right; right; lia]).
    rewrite (Hz o (conj Hlo Hhi)) in Hlb'; inv Hlb'; exact I.
Qed.

(** Plain `bcopy` preserves `ram_all4_jrb_star3_bit0`, `mem_no_blk_ptr b0`, and `Mem.valid_block`. *)
Theorem hw_bcopy_preserves_ram_and_noblk :
  forall ge b_save b_s o_s b_d o_d n m t vres m',
    hw_bcopy_abi ge ->
    external_call (EF_external "bcopy" sg_bcopy_hw) ge [Vptr b_s o_s; Vptr b_d o_d; Vint n] m t vres m' ->
    (b_d <> b_save \/ 448 <= Ptrofs.unsigned o_d \/
     (b_s = b_save /\ b_d = b_save /\ Int.unsigned n = 56 /\
      exists fs cs fd cd,
        0 <= fs < 4 /\ 0 <= cs < 2 /\ Ptrofs.unsigned o_s = 112 * fs + 56 * cs /\
        0 <= fd < 4 /\ 0 <= cd < 2 /\ Ptrofs.unsigned o_d = 112 * fd + 56 * cd)) ->
    ram_all4_jrb_star3_bit0 b_save m ->
    t = E0 /\ vres = Vundef /\ Mem.nextblock m' = Mem.nextblock m /\
    ram_all4_jrb_star3_bit0 b_save m' /\
    (forall b0, mem_no_blk_ptr b0 m -> mem_no_blk_ptr b0 m') /\
    Mem.unchanged_on (fun b o => b <> b_d \/ o < Ptrofs.unsigned o_d \/ Ptrofs.unsigned o_d + Int.unsigned n <= o) m m'.
Proof.
  intros ge b_save b_s o_s b_d o_d n m t vres m' Hbc Hec Hcase Hram.
  destruct (Hbc _ _ _ _ _ Hec) as (b_s' & o_s' & b_d' & o_d' & n' & Eargs & Ht & Hvr & Enb & Hu & Hcp_eq);
    inversion Eargs; clear Eargs; subst b_s' o_s' b_d' o_d' n'.
  split; [exact Ht | split; [exact Hvr | split; [exact Enb | split; [| split; [| exact Hu]]]]].
  - destruct Hcase as [Hne | [H448 | (-> & -> & Hn56 & fs & cs & fd & cd & Hfs & Hcs & Eos & Hfd & Hcd & Eod)]].
    + eapply ram_all4_unchanged_on; [eapply Mem.unchanged_on_implies; [exact Hu | intros b o [-> _] _; left; exact (not_eq_sym Hne)] | exact Hram].
    + eapply ram_all4_unchanged_on; [eapply Mem.unchanged_on_implies; [exact Hu | intros b o [-> (fi & cp & Hfi & Hcp & ->)] _; right; left; unfold eep_jrb_star3_ofs; lia] | exact Hram].
    + intros fi cp Hfi Hcp; set (o := eep_jrb_star3_ofs fi cp).
      destruct (Z.eq_dec (112 * fi + 56 * cp) (112 * fd + 56 * cd)) as [Eslot | Hnslot].
      * destruct (Hram fs cs Hfs Hcs) as (sb & Hld_s & Hb_s).
        destruct (load_mint8unsigned_from_loadbytes _ _ _ _ Hld_s) as (by0 & Hlb_s & <-).
        pose proof (Hcp_eq 14 ltac:(lia)) as H14; rewrite Eod, Eos in H14.
        replace (112 * fd + 56 * cd + 14) with o in H14 by (unfold o, eep_jrb_star3_ofs; lia).
        replace (112 * fs + 56 * cs + 14) with (eep_jrb_star3_ofs fs cs) in H14 by reflexivity.
        rewrite Hlb_s in H14; exists (Int.repr (Byte.unsigned by0)); split;
          [exact (loadbytes_1_load_mint8unsigned m' b_save o by0 H14) | exact Hb_s].
      * destruct (Hram fi cp Hfi Hcp) as (sb & Hld & Hb); exists sb; split; [| exact Hb].
        eapply Mem.load_unchanged_on; [exact Hu | intros x Hx; cbn [size_chunk] in Hx; unfold o, eep_jrb_star3_ofs in Hx; rewrite Eod, Hn56;
          destruct (Z_lt_ge_dec (112 * fi + 56 * cp) (112 * fd + 56 * cd)); [right; left; lia | right; right; lia] | exact Hld].
  - intros b0 Hnb; apply mem_no_blk_ptr_from_1byte; intros b o mv Hlb'.
    destruct (peq b b_d) as [-> | Hne];
      [destruct (Z_le_gt_dec (Ptrofs.unsigned o_d) o) as [Hlo | Hlo];
        [destruct (Z_lt_ge_dec o (Ptrofs.unsigned o_d + Int.unsigned n)) as [Hhi | Hhi] |] |];
      try (eapply Hnb; [eapply loadbytes_1_unchanged_rev; [exact Hu | exact Enb | | exact Hlb'] | left; reflexivity];
           first [left; exact Hne | right; left; lia | right; right; lia]).
    pose proof (Hcp_eq (o - Ptrofs.unsigned o_d) ltac:(lia)) as Hci.
    replace (Ptrofs.unsigned o_d + (o - Ptrofs.unsigned o_d)) with o in Hci by lia.
    rewrite Hlb' in Hci; eapply Hnb; [symmetry; exact Hci | left; reflexivity].
Qed.

(** Plain `hw_save_extcall_abi` ALONE proves `Mem.valid_block`, `mem_no_blk_ptr b0`,
    and `val_no_blk b0 vres` for ALL 4 `save_file.prog` externals (`bzero`, `bcopy`,
    `osEepromLongRead`, `osEepromLongWrite`) with ZERO extra non-leakage axiom! *)
Theorem hw_save_extcall_preserves_noblk :
  forall (ge : genv) b_save b_er b_ew,
    Genv.find_symbol ge save_file._osEepromLongRead = Some b_er ->
    Genv.find_symbol ge save_file._osEepromLongWrite = Some b_ew ->
    hw_save_extcall_abi ge b_save ->
    forall fd vargs m t m' vres,
      (fd = External (EF_external "bzero" sg_bzero_hw) [tptr tvoid; tuint] tvoid cc_default \/
       fd = External (EF_external "bcopy" sg_bcopy_hw) [tptr tvoid; tptr tvoid; tuint] tvoid cc_default \/
       fd = External (EF_external "osEepromLongRead" sg_eeprom_sf)
               [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default \/
       fd = External (EF_external "osEepromLongWrite" sg_eeprom_sf)
               [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default) ->
      eval_funcall function_entry2 ge m fd vargs t m' vres ->
      Mem.nextblock m' = Mem.nextblock m /\
      (forall b0, mem_no_blk_ptr b0 m -> mem_no_blk_ptr b0 m') /\
      (forall b0, val_no_blk b0 vres).
Proof.
  intros ge b_save b_er b_ew Her Hew Habi fd vargs m t m' vres Hfd Hfc.
  destruct Hfd as [-> | [-> | [-> | ->]]].
  - inv Hfc; destruct (hs_bzero _ _ Habi _ _ _ _ _ ltac:(eassumption)) as (b_d & o_d & n & _ & _ & -> & Enb & Hu & Hz).
    split; [exact Enb | split; [| intros; exact I]].
    intros b0 Hnb; apply mem_no_blk_ptr_from_1byte; intros b o mv Hlb'.
    destruct (peq b b_d) as [-> | Hne];
      [destruct (Z_le_gt_dec (Ptrofs.unsigned o_d) o) as [Hlo | Hlo];
        [destruct (Z_lt_ge_dec o (Ptrofs.unsigned o_d + Int.unsigned n)) as [Hhi | Hhi] |] |];
      try (eapply Hnb; [eapply loadbytes_1_unchanged_rev; [exact Hu | exact Enb | | exact Hlb'] | left; reflexivity];
           first [left; exact Hne | right; left; lia | right; right; lia]).
    rewrite (Hz o (conj Hlo Hhi)) in Hlb'; inv Hlb'; exact I.
  - inv Hfc; destruct (hs_bcopy _ _ Habi _ _ _ _ _ ltac:(eassumption)) as (b_s & o_s & b_d & o_d & n & _ & _ & -> & Enb & Hu & Hcp).
    split; [exact Enb | split; [| intros; exact I]].
    intros b0 Hnb; apply mem_no_blk_ptr_from_1byte; intros b o mv Hlb'.
    destruct (peq b b_d) as [-> | Hne];
      [destruct (Z_le_gt_dec (Ptrofs.unsigned o_d) o) as [Hlo | Hlo];
        [destruct (Z_lt_ge_dec o (Ptrofs.unsigned o_d + Int.unsigned n)) as [Hhi | Hhi] |] |];
      try (eapply Hnb; [eapply loadbytes_1_unchanged_rev; [exact Hu | exact Enb | | exact Hlb'] | left; reflexivity];
           first [left; exact Hne | right; left; lia | right; right; lia]).
    pose proof (Hcp (o - Ptrofs.unsigned o_d) ltac:(lia)) as Hci;
      replace (Ptrofs.unsigned o_d + (o - Ptrofs.unsigned o_d)) with o in Hci by lia;
      rewrite Hlb' in Hci; eapply Hnb; [symmetry; exact Hci | left; reflexivity].
  - destruct (hs_eep_read _ _ Habi _ _ _ _ _ _ Her Hfc)
      as ([st ->] & Enb & [[-> _] | (_ & addr & _ & _ & bs & _ & _ & _ & Hu & Hdst)]).
    + split; [reflexivity | split; [intros b0 H; exact H | intros; exact I]].
    + split; [exact Enb | split; [| intros; exact I]].
      intros b0 Hnb; apply mem_no_blk_ptr_from_1byte; intros b o mv Hlb'.
      destruct (peq b b_save) as [-> | Hne];
        [destruct (Z_le_gt_dec (8 * Int.unsigned addr) o) as [Hlo | Hlo];
          [destruct (Z_lt_ge_dec o (8 * Int.unsigned addr + Z.of_nat (List.length bs))) as [Hhi | Hhi] |] |];
        try (eapply Hnb; [eapply loadbytes_1_unchanged_rev; [exact Hu | exact Enb | | exact Hlb'] | left; reflexivity];
             first [left; exact Hne | right; left; lia | right; right; lia]).
      pose proof (Hdst (Z.to_nat (o - 8 * Int.unsigned addr)) ltac:(lia)) as Hd;
        replace (8 * Int.unsigned addr + Z.of_nat (Z.to_nat (o - 8 * Int.unsigned addr))) with o in Hd by lia;
        rewrite Hd in Hlb'; inv Hlb'; exact I.
  - destruct (hs_eep_write _ _ Habi _ _ _ _ _ _ Hew Hfc) as ([st ->] & -> & _).
    split; [reflexivity | split; [intros b0 H; exact H | intros; exact I]].
Qed.
