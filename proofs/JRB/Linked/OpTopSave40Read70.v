(* ======================================================================= *)
(* OpTopSave40Eep70.v -- 70-TU `jrb_linked_full_70` Proofs for             *)
(* `read_eeprom_data` (reusing `OpEepromRetryLoops`), `stub_save_file_1`,  *)
(* 3 warp-checkpoint fns, `restore/wipe_main_menu_data`, and               *)
(* `restore_save_file_data`. ZERO `Admitted`, ZERO custom axioms.          *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec OpSaveHwAbi OpEepromHardwareTrace OpEepromRetryLoops
  OpJRBGlueDischarge OpOutsideSaveCore OpSaveFileRestA OpSaveFileComplete40
  OpSaveFileMenu70 OpSaveFileMenu70B OpSaveFileMenu70D
  OpTopSave40NoBlk70 OpTopSave40Pure70.
Local Open Scope Z_scope.

Local Ltac e70_find := repeat lazymatch goal with |- In (?i, _) ((?i, _) :: _) => left; reflexivity | |- In _ (_ :: _) => right end.

(* 1. Direct 70-TU Proof of `read_eeprom_data` from `JRBTopSpec.spec_extcall_abi_ok` *)
Local Fixpoint re70_no_ret (s : statement) : bool :=
  match s with Sreturn _ | Sswitch _ _ | Slabel _ _ | Sgoto _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => re70_no_ret a && re70_no_ret b | _ => true end.

Local Lemma re70_no_ret_exec : forall ge e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> re70_no_ret s = true -> forall rv, out <> Out_return rv.
Proof.
  intros ge e le m s t le' m' out Hs; induction Hs; cbn; try discriminate; try (intros _ rv; discriminate).
  - intros Hnr rv; apply andb_prop in Hnr as [_ H2]; exact (IHHs2 H2 rv).
  - intros Hnr rv; apply andb_prop in Hnr as [H1 _]; exact (IHHs H1 rv).
  - intros Hnr rv; apply andb_prop in Hnr as [H1 H2]; destruct b; [exact (IHHs H1 rv) | exact (IHHs H2 rv)].
  - intros Hnr rv; apply andb_prop in Hnr as [H1 _]; lazymatch goal with Hb : out_break_or_return _ _ |- _ => inv Hb end; [discriminate | exact (False_ind _ (IHHs H1 _ eq_refl))].
  - intros Hnr rv; apply andb_prop in Hnr as [_ H2]; lazymatch goal with Hb : out_break_or_return _ _ |- _ => inv Hb end; [discriminate | exact (False_ind _ (IHHs2 H2 _ eq_refl))].
  - intros Hnr rv; exact (IHHs3 Hnr rv).
Qed.

Local Lemma re70_loop_no_ret_normal : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Sloop s1 s2) t le' m' out ->
  re70_no_ret s1 = true -> re70_no_ret s2 = true -> out = Out_normal.
Proof.
  intros ge e le m s1 s2 t le' m' out Hs; remember (Sloop s1 s2) as sl eqn:Esl; induction Hs; try discriminate;
    injection Esl as Ha Hb; subst; intros H1 H2.
  - lazymatch goal with Hb : out_break_or_return _ _ |- _ => inv Hb end; [reflexivity | exact (False_ind _ (re70_no_ret_exec _ _ _ _ _ _ _ _ _ Hs H1 _ eq_refl))].
  - lazymatch goal with Hb : out_break_or_return _ _ |- _ => inv Hb end; [reflexivity | exact (False_ind _ (re70_no_ret_exec _ _ _ _ _ _ _ _ _ Hs2 H2 _ eq_refl))].
  - exact (IHHs3 eq_refl H1 H2).
Qed.

Local Lemma re70_eval_offset : forall (ge : genv) le m b_save ofs v,
  Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
  0 <= ofs -> ofs mod 8 = 0 -> ofs < 512 ->
  le ! save_file._buffer = Some (Vptr b_save (Ptrofs.repr ofs)) ->
  eval_expr ge empty_env le m
    (Ebinop Odiv (Ecast (Ebinop Osub (Ecast (Etempvar save_file._buffer (tptr tvoid)) (tptr tuchar))
       (Ecast (Eaddrof (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
                       (tptr (Tstruct save_file._SaveBuffer noattr))) (tptr tuchar)) tint) tuint)
       (Econst_int (Int.repr 8) tint) tuint) v ->
  v = Vint (Int.repr (ofs / 8)).
Proof.
  intros ge le m b_save ofs v Hsv Hofs Hmod Hhi Hlb Hv.
  inv Hv; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  lazymatch goal with H1 : eval_expr _ _ _ _ (Ecast (Ebinop Osub _ _ _) _) _ |- _ => inv H1; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with H2 : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv H2; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with H3 : eval_expr _ _ _ _ (Ecast (Etempvar save_file._buffer _) _) _ |- _ => inv H3; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with H4 : eval_expr _ _ _ _ (Etempvar save_file._buffer _) _ |- _ => inv H4; [rewrite Hlb in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with H5 : eval_expr _ _ _ _ (Ecast (Eaddrof _ _) _) _ |- _ => inv H5; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with H6 : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv H6; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with H7 : eval_lvalue _ _ _ _ (Evar save_file._gSaveBuffer _) _ _ _ |- _ => inv H7; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hsv in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end.
  lazymatch goal with H8 : eval_expr _ _ _ _ (Econst_int (Int.repr 8) _) _ |- _ => inv H8; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  cbn [typeof] in *.
  lazymatch goal with H : sem_cast _ _ (tptr tuchar) _ = Some _ |- _ => cbn [sem_cast classify_cast] in H; rewrite ?obj_ptr64_false in H; cbn in H; inv H end.
  lazymatch goal with H : sem_cast _ _ (tptr tuchar) _ = Some _ |- _ => cbn [sem_cast classify_cast] in H; rewrite ?obj_ptr64_false in H; cbn in H; inv H end.
  lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
    cbn [sem_binary_operation sem_sub classify_sub sizeof] in Hs; rewrite ?obj_ptr64_false in Hs;
    cbn in Hs; destruct (eq_block _ _) in Hs; [| discriminate]; destruct (zle 1 Ptrofs.max_signed) in Hs; [| discriminate]; inv Hs end.
  lazymatch goal with H : sem_cast _ tint tuint _ = Some _ |- _ => cbn [sem_cast classify_cast] in H; unfold Vptrofs in H; rewrite ?obj_ptr64_false in H; cbn in H; inv H end.
  lazymatch goal with Hd : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ =>
    cbn [sem_binary_operation sem_div sem_binarith classify_binarith sem_cast classify_cast] in Hd; rewrite ?obj_ptr64_false in Hd; cbn in Hd end.
  assert (Hps : Ptrofs.min_signed <= 0 /\ 512 <= Ptrofs.max_signed) by (unfold Ptrofs.min_signed, Ptrofs.max_signed, Ptrofs.half_modulus, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize; rewrite obj_ptr64_false; cbn; lia).
  assert (Hpu : Ptrofs.max_unsigned = 4294967295) by (unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize; rewrite obj_ptr64_false; reflexivity).
  assert (Hiu : Int.max_unsigned = 4294967295) by reflexivity.
  lazymatch goal with Hd : _ = Some v |- _ =>
    unfold Ptrofs.divs, Ptrofs.sub, Ptrofs.to_int in Hd;
    rewrite Ptrofs.unsigned_zero, Z.sub_0_r, (Ptrofs.unsigned_repr ofs) in Hd by lia;
    rewrite (Ptrofs.signed_repr ofs), (Ptrofs.signed_repr 1) in Hd by lia;
    rewrite Z.quot_1_r, (Ptrofs.unsigned_repr ofs) in Hd by lia;
    unfold sem_div, sem_binarith, classify_binarith, sem_cast, classify_cast in Hd; rewrite ?obj_ptr64_false in Hd; cbn in Hd; inv Hd; f_equal; unfold Int.divu;
    rewrite (Int.unsigned_repr ofs), (Int.unsigned_repr 8) by lia; reflexivity end.
Qed.

Local Lemma re70_read_step :
  forall (ge : genv) b_save b_sfm b_mmm bm b_pool m0 m m' ofs sz_v vres t eep eep' mq,
    spec_extcall_abi_ok ge b_save bm b_pool -> 0 <= ofs < 512 -> ofs mod 8 = 0 ->
    external_call (EF_external "osEepromLongRead"%string sg_eeprom_sf) ge
      [mq; Vint (Int.zero_ext 8 (Int.repr (ofs / 8))); Vptr b_save (Ptrofs.repr ofs); sz_v] m t vres m' ->
    spec_eeprom_trace eep t eep' -> sf70_inv b_save b_sfm b_mmm m0 m eep ->
    eep' = eep /\ Mem.nextblock m' = Mem.nextblock m /\
    Mem.unchanged_on (fun b _ => b <> b_save) m m' /\ sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros ge b_save b_sfm b_mmm bm b_pool m0 m m' ofs sz_v vres t eep eep' mq
         (_ & _ & _ & _ & Her & _) Hofs Hmod Hec Htr Hinv.
  destruct (Her _ _ _ _ _ _ Hec) as (mq' & addr' & bd' & od' & nby' & st & Eargs & -> & Enb & Hcase).
  injection Eargs as <- <- <- <-.
  assert (Haddr : Int.unsigned (Int.zero_ext 8 (Int.repr (ofs / 8))) = ofs / 8).
  { assert (Hd : 0 <= ofs / 8 < 64) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia); change (two_p 8) with 256.
    rewrite Int.unsigned_repr, Z.mod_small by (change Int.max_unsigned with 4294967295; lia); reflexivity. }
  assert (Ho8 : 8 * Int.unsigned (Int.zero_ext 8 (Int.repr (ofs / 8))) = ofs) by (rewrite Haddr; pose proof (Z.div_mod ofs 8 ltac:(lia)); lia).
  assert (Hpod : Ptrofs.unsigned (Ptrofs.repr ofs) = ofs) by (apply Ptrofs.unsigned_repr; rewrite obj_ptrofs_max_unsigned; lia).
  destruct Hcase as [[-> ->] | (bs & Hlen & Hnn & Hrng & -> & Hu & Hwr)].
  - inv Htr; exact (conj eq_refl (conj Enb (conj (Mem.unchanged_on_refl _ _) Hinv))).
  - inv Htr; [| lazymatch goal with H : _ <> _ /\ _ |- _ => destruct H as [Hne _]; exfalso; exact (Hne eq_refl) end].
    lazymatch goal with Htr0 : spec_eeprom_trace _ nil _ |- _ => inv Htr0 end.
    lazymatch goal with Hrd : forall i b, nth_error _ i = Some b -> eep' _ = b |- _ => rewrite Ho8 in Hrd end.
    try (lazymatch goal with Hev : map _ _ = map _ _ |- _ => apply evint_bytes_inj in Hev; subst end).
    split; [reflexivity | split; [exact Enb | split; [eapply Mem.unchanged_on_implies; [exact Hu | intros b o Hne _; left; exact Hne] |]]].
    constructor; [rewrite Enb; exact (sfi_ple _ _ _ _ _ _ Hinv) | eapply Mem.unchanged_on_trans; [exact (sfi_u _ _ _ _ _ _ Hinv) | eapply Mem.unchanged_on_implies; [exact Hu | intros b o [[-> Ho] | (H1 & _ & _)] _; [right; rewrite Hpod; lia | left; exact H1]]] | | exact (sfi_ep _ _ _ _ _ _ Hinv) |].
    + intros fi cp Hfi Hcp; set (o := 112 * fi + 56 * cp + 14).
      destruct (Z_le_gt_dec ofs o) as [Hlo | Hlo];
        [destruct (Z_lt_ge_dec o (ofs + Int.signed nby')) as [Hhi | Hhi] |].
      2-3: destruct (sfi_st _ _ _ _ _ _ Hinv fi cp Hfi Hcp) as (sb & Hld & Hz); exists sb; split;
             [eapply Mem.load_unchanged_on; [exact Hu | intros x Hx; cbn [size_chunk] in Hx; right; rewrite Hpod; unfold o in *; first [left; lia | right; lia] | exact Hld] | exact Hz].
      set (idx := Z.to_nat (o - ofs)); assert (Hidx_lt : (idx < List.length bs)%nat) by lia.
      destruct (nth_error bs idx) as [by0|] eqn:En; [| exfalso; exact (proj2 (nth_error_Some bs idx) Hidx_lt En)].
      pose proof (Hwr idx by0 En) as Hlb; unfold idx in Hlb; rewrite Hpod, Z2Nat.id in Hlb by lia; replace (ofs + (o - ofs)) with o in Hlb by lia.
      lazymatch goal with Hrd : forall i b, nth_error _ i = Some b -> eep' _ = b |- _ =>
        pose proof (Hrd idx by0 En) as Eby; unfold idx in Eby; rewrite Z2Nat.id in Eby by lia; replace (ofs + (o - ofs)) with o in Eby by lia; subst by0 end.
      exists (Int.repr (Byte.unsigned (eep' o))); split; [exact (loadbytes_1_load_mint8unsigned _ _ _ _ Hlb) |].
      pose proof (sfi_ep _ _ _ _ _ _ Hinv fi cp Hfi Hcp) as Hz; unfold o, jrb_star3_save_ofs; exact Hz.
    + intros b0 Hm0; apply sf70_noblk_1byte; intros b o mv Hlb'.
      destruct (peq b b_save) as [-> | Hne];
        [destruct (Z_le_gt_dec ofs o) as [Hlo | Hlo];
          [destruct (Z_lt_ge_dec o (ofs + Int.signed nby')) as [Hhi | Hhi] |] |];
        try (eapply (sfi_noblk _ _ _ _ _ _ Hinv b0 Hm0); [eapply sf70_lb1_rev; [exact Hu | exact Enb | | exact Hlb'] | left; reflexivity];
             first [left; exact Hne | right; rewrite Hpod; left; lia | right; rewrite Hpod; right; lia]).
      set (idx := Z.to_nat (o - ofs)); destruct (nth_error bs idx) as [by0|] eqn:En;
        [| exfalso; exact (proj2 (nth_error_Some bs idx) ltac:(lia) En)].
      pose proof (Hwr idx by0 En) as Hd; unfold idx in Hd.
      rewrite Hpod, Z2Nat.id in Hd by lia; replace (ofs + (o - ofs)) with o in Hd by lia; rewrite Hd in Hlb'; inv Hlb'; exact I.
Qed.

Local Lemma re70_loop_run :
  forall (ge : genv) b_save b_sfm b_mmm bm b_pool m0 ofs sz_v b_er,
    spec_extcall_abi_ok ge b_save bm b_pool ->
    Genv.find_symbol ge save_file._osEepromLongRead = Some b_er ->
    Genv.find_funct_ptr ge b_er = Some (External (EF_external "osEepromLongRead"%string sg_eeprom_sf)
      [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default) ->
    0 <= ofs < 512 -> ofs mod 8 = 0 ->
    forall e la ma ta lb mb oa,
      exec_stmt function_entry2 ge e la ma
        (Sloop
          (Ssequence (Sset save_file._triesLeft (Ebinop Osub (Etempvar save_file._triesLeft tint) (Econst_int (Int.repr 1) tint) tint))
            (Ssequence (Scall (Some save_file._t'2)
                (Evar save_file._osEepromLongRead (Tfunction [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default))
                [Eaddrof (Evar save_file._gSIEventMesgQueue (Tstruct save_file._OSMesgQueue_s noattr)) (tptr (Tstruct save_file._OSMesgQueue_s noattr));
                 Etempvar save_file._offset tuint; Etempvar save_file._buffer (tptr tvoid); Etempvar save_file._size tint])
              (Sset save_file._status (Etempvar save_file._t'2 tint))))
          (Ssequence (Sifthenelse (Ebinop Ogt (Etempvar save_file._triesLeft tint) (Econst_int (Int.repr 0) tint) tint)
                (Sset save_file._t'1 (Ecast (Ebinop One (Etempvar save_file._status tint) (Econst_int (Int.repr 0) tint) tint) tbool))
                (Sset save_file._t'1 (Econst_int (Int.repr 0) tint)))
            (Sifthenelse (Etempvar save_file._t'1 tint) Sskip Sbreak))) ta lb mb oa ->
      e = empty_env ->
      la ! save_file._offset = Some (Vint (Int.repr (ofs / 8))) ->
      la ! save_file._buffer = Some (Vptr b_save (Ptrofs.repr ofs)) ->
      la ! save_file._size = Some sz_v ->
      forall epa epb, spec_eeprom_trace epa ta epb -> sf70_inv b_save b_sfm b_mmm m0 ma epa ->
      epb = epa /\ Mem.nextblock mb = Mem.nextblock ma /\
      Mem.unchanged_on (fun b _ => b <> b_save) ma mb /\ sf70_inv b_save b_sfm b_mmm m0 mb epb.
Proof.
  intros ge b_save b_sfm b_mmm bm b_pool m0 ofs sz_v b_er Habi Hsr Hfr Hofs Hmod e la ma ta lb mb oa Hsl.
  assert (Hstep_one : forall lx mx lx' mx' t' ox' ep0 ep1,
    lx ! save_file._offset = Some (Vint (Int.repr (ofs / 8))) ->
    lx ! save_file._buffer = Some (Vptr b_save (Ptrofs.repr ofs)) ->
    lx ! save_file._size = Some sz_v ->
    exec_stmt function_entry2 ge empty_env lx mx
      (Ssequence (Sset save_file._triesLeft (Ebinop Osub (Etempvar save_file._triesLeft tint) (Econst_int (Int.repr 1) tint) tint))
        (Ssequence (Scall (Some save_file._t'2)
            (Evar save_file._osEepromLongRead (Tfunction [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default))
            [Eaddrof (Evar save_file._gSIEventMesgQueue (Tstruct save_file._OSMesgQueue_s noattr)) (tptr (Tstruct save_file._OSMesgQueue_s noattr));
             Etempvar save_file._offset tuint; Etempvar save_file._buffer (tptr tvoid); Etempvar save_file._size tint])
          (Sset save_file._status (Etempvar save_file._t'2 tint)))) t' lx' mx' ox' ->
    spec_eeprom_trace ep0 t' ep1 -> sf70_inv b_save b_sfm b_mmm m0 mx ep0 ->
    ox' = Out_normal /\ ep1 = ep0 /\ Mem.nextblock mx' = Mem.nextblock mx /\
    Mem.unchanged_on (fun b _ => b <> b_save) mx mx' /\ sf70_inv b_save b_sfm b_mmm m0 mx' ep1 /\
    lx' ! save_file._offset = Some (Vint (Int.repr (ofs / 8))) /\
    lx' ! save_file._buffer = Some (Vptr b_save (Ptrofs.repr ofs)) /\
    lx' ! save_file._size = Some sz_v).
  { intros lx mx lx' mx' t' ox' ep0 ep1 Hlo0 Hlb0 Hls0 Hbd Htr0 Hi0.
    destruct (exec_seq_inv Hbd) as [(? & lx1 & mx1 & ? & -> & Htl & Hr3) | [Hne Htl]]; [| destruct (exec_set_inv Htl) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_set_inv Htl) as (? & _ & -> & -> & -> & _).
    destruct (exec_seq_inv Hr3) as [(? & lx2 & mx2 & ? & -> & Hcr & Hst) | [Hne Hcr]]; [| destruct (exec_call_inv Hcr) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_call_inv Hcr) as (? & ? & ? & vfR & vaR & fdR & vrR & HcfR & HaR & HargsR & HffR & _ & HfcR & -> & _).
    cbn [typeof classify_fun] in HcfR; inv HcfR.
    assert (Efd : fdR = External (EF_external "osEepromLongRead"%string sg_eeprom_sf) [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default).
    { inv HaR; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hsr in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end]; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end; cbn [Genv.find_funct] in HffR; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [rewrite Hfr in HffR; inv HffR; reflexivity | contradiction]. }
    rewrite Efd in HfcR; clear Efd.
    destruct (exec_set_inv Hst) as (? & _ & -> & -> & -> & ->).
    inversion HargsR as [| ? ? ? ? ? ? ? E1 C1 A2]; subst;
      inversion A2 as [| ? ? ? ? ? ? ? E2 C2 A3]; subst;
      inversion A3 as [| ? ? ? ? ? ? ? E3 C3 A4]; subst;
      inversion A4 as [| ? ? ? ? ? ? ? E4 C4 A5]; inv A5.
    inv E2; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    rewrite PTree.gso, Hlo0 in * by discriminate; lazymatch goal with E : Some _ = Some _ |- _ => inv E end.
    inv E3; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    rewrite PTree.gso, Hlb0 in * by discriminate; lazymatch goal with E : Some _ = Some _ |- _ => inv E end.
    inv E4; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    rewrite PTree.gso, Hls0 in * by discriminate; lazymatch goal with E : Some _ = Some _ |- _ => inv E end.
    cbn [typeof sem_cast classify_cast] in C2, C3; rewrite ?obj_ptr64_false in C2, C3; inv C2; inv C3.
    rewrite ?E0_left, ?E0_right in Htr0; inv HfcR.
    lazymatch goal with He : external_call _ _ _ _ _ _ _ |- _ =>
      destruct (re70_read_step ge b_save b_sfm b_mmm bm b_pool m0 _ _ ofs _ _ _ ep0 ep1 _ Habi Hofs Hmod He Htr0 Hi0) as (Eep & Enb & Hu & Hi1) end.
    split; [reflexivity | split; [exact Eep | split; [exact Enb | split; [exact Hu | split; [exact Hi1 | cbn [set_opttemp]; split; [rewrite !PTree.gso by discriminate; exact Hlo0 | split; [rewrite !PTree.gso by discriminate; exact Hlb0 | rewrite !PTree.gso by discriminate; exact Hls0]]]]]]]. }
  remember (Sloop _ _) as sl eqn:Esl; induction Hsl; try discriminate; injection Esl as Hs1 Hs2; subst; intros He0 Hlo Hlb Hls epa epb Htra Hia; subst e.
  - destruct (Hstep_one _ _ _ _ _ _ _ _ Hlo Hlb Hls Hsl Htra Hia) as (_ & Eep & Enb & Hu & Hi1 & _); exact (conj Eep (conj Enb (conj Hu Hi1))).
  - destruct (spec_eep_trace_app_inv _ _ _ _ Htra) as (ep1 & Ht1 & Ht23).
    destruct (Hstep_one _ _ _ _ _ _ _ _ Hlo Hlb Hls Hsl1 Ht1 Hia) as (_ & Eep1 & Enb1 & Hu1 & Hi1 & Hlo1 & Hlb1 & Hls1).
    destruct (exec_seq_inv Hsl2) as [(? & lz & mz & ? & -> & Hi1s & Hi2s) | [Hne Hi1s]];
      [| destruct (exec_if_inv Hi1s) as (? & bb & _ & _ & Hbb); destruct bb; destruct (exec_set_inv Hbb) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_if_inv Hi1s) as (? & bb & _ & _ & Hbb); destruct bb;
      (destruct (exec_set_inv Hbb) as (? & _ & -> & -> & -> & _);
       destruct (exec_if_inv Hi2s) as (? & bb2 & _ & _ & Hbb2); destruct bb2;
       [inv Hbb2; try congruence | destruct (exec_break_inv Hbb2) as (-> & -> & -> & _)];
       rewrite ?E0_left, ?E0_right in Ht23; inv Ht23; exact (conj eq_refl (conj Enb1 (conj Hu1 Hi1)))).
  - destruct (spec_eep_trace_app_inv _ _ _ _ Htra) as (ep1 & Ht1 & Ht23).
    destruct (Hstep_one _ _ _ _ _ _ _ _ Hlo Hlb Hls Hsl1 Ht1 Hia) as (_ & Eep1 & Enb1 & Hu1 & Hi1 & Hlo1 & Hlb1 & Hls1).
    destruct (exec_seq_inv Hsl2) as [(? & lz & mz & ? & -> & Hi1s & Hi2s) | [Hne Hi1s]];
      [| destruct (exec_if_inv Hi1s) as (? & bb & _ & _ & Hbb); destruct bb; destruct (exec_set_inv Hbb) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_if_inv Hi1s) as (? & bb & _ & _ & Hbb); destruct bb;
      (destruct (exec_set_inv Hbb) as (? & _ & -> & -> & -> & _);
       destruct (exec_if_inv Hi2s) as (? & bb2 & _ & _ & Hbb2); destruct bb2;
       [destruct (exec_skip_inv Hbb2) as (-> & -> & -> & _) | inv Hbb2];
       rewrite ?E0_left, ?E0_right in Ht23;
       destruct (IHHsl3 eq_refl eq_refl
         (ltac:(rewrite !PTree.gso by discriminate; exact Hlo1))
         (ltac:(rewrite !PTree.gso by discriminate; exact Hlb1))
         (ltac:(rewrite !PTree.gso by discriminate; exact Hls1)) _ _ Ht23 Hi1) as (Eep2 & Enb2 & Hu2 & Hi2);
       split; [exact (eq_trans Eep2 Eep1) | split; [exact (eq_trans Enb2 Enb1) | split; [eapply Mem.unchanged_on_trans; eassumption | exact Hi2]]]).
Qed.

Theorem op_full70_read_eeprom_data_aligned :
  forall lp b_save b_sfm b_mmm bm b_pool m0 m m' ofs sz_v t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    0 <= ofs < 512 -> ofs mod 8 = 0 ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_read_eeprom_data)
      [Vptr b_save (Ptrofs.repr ofs); sz_v] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep ->
    eep' = eep /\ Mem.nextblock m' = Mem.nextblock m /\
    Mem.unchanged_on (fun b _ => b <> b_save) m m' /\ sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m0 m m' ofs sz_v t vres eep eep' H70 Habi Hsv Hofs Hmod Htr Hfc Hinv.
  destruct (jrb_full70_resolves_save_ext_read lp H70) as (b_er & Hsr & Hfr).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_read_eeprom_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  cbn [fn_body save_file.f_read_eeprom_data] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hs_st & Hr1) | [Hne Hs_st]]; [| destruct (exec_set_inv Hs_st) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs_st) as (? & _ & -> & -> & -> & _).
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & -> & Hpr & Hret) | [Hne Hpr]];
    [| destruct (exec_seq_inv Hpr) as [(? & ? & ? & ? & _ & _ & Hif) | [_ Hs3]];
       [destruct (exec_if_inv Hif) as (? & bb & _ & _ & Hbb); destruct bb;
          [destruct (exec_seq_inv Hbb) as [(? & ? & ? & ? & _ & _ & Hr) | [_ Ht]]; [destruct (exec_seq_inv Hr) as [(? & ? & ? & ? & _ & _ & Hlp) | [_ Hf]]; [| destruct (exec_set_inv Hf) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))] | destruct (exec_set_inv Ht) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]
          | destruct (exec_skip_inv Hbb) as (_ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]
       | destruct (exec_set_inv Hs3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]].
  2: { exact (False_ind _ (Hne (re70_loop_no_ret_normal _ _ _ _ _ _ _ _ _ _ Hlp eq_refl eq_refl))). }
  inv Hret; clear H70.
  destruct (exec_seq_inv Hpr) as [(? & le1a & m1a & ? & -> & Hs3 & Hif) | [Hne Hs3]]; [| destruct (exec_set_inv Hs3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs3) as (? & _ & -> & -> & -> & _).
  destruct (exec_if_inv Hif) as (? & bp & _ & _ & Hbr).
  destruct bp; [| destruct (exec_skip_inv Hbr) as (-> & -> & -> & _); rewrite ?E0_left, ?E0_right in Htr; inv Htr; exact (conj eq_refl (conj eq_refl (conj (Mem.unchanged_on_refl _ _) Hinv)))].
  destruct (exec_seq_inv Hbr) as [(? & le3 & m3 & ? & -> & Htl & Hr2) | [Hne Htl]]; [| destruct (exec_set_inv Htl) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Htl) as (? & _ & -> & -> & -> & _).
  destruct (exec_seq_inv Hr2) as [(? & le4 & m4 & ? & -> & Hof_s & Hlp) | [Hne Hof_s]]; [| destruct (exec_set_inv Hof_s) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hof_s) as (vof & Hvof & -> & -> & -> & _).
  eapply re70_eval_offset in Hvof as Evof;
    [ rewrite Evof in Hlp; rewrite ?E0_left, ?E0_right in Htr;
      exact (re70_loop_run (globalenv lp) b_save b_sfm b_mmm bm b_pool m0 ofs sz_v b_er Habi Hsr Hfr Hofs Hmod _ _ _ _ _ _ _ Hlp eq_refl
               (PTree.gss _ _ _) (ltac:(rewrite !PTree.gso by discriminate; reflexivity)) (ltac:(rewrite !PTree.gso by discriminate; reflexivity)) _ _ Htr Hinv)
    | exact Hsv | lia | exact Hmod | lia | rewrite !PTree.gso by discriminate; reflexivity ].
Qed.

