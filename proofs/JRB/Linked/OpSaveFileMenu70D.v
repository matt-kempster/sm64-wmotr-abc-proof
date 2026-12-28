(* ======================================================================= *)
(* OpSaveFileMenu70D.v -- 70-TU `write_eeprom_data` 4-try retry loop on    *)
(* `sf70_inv` directly against frozen `JRBTopSpec.spec_extcall_abi_ok`.    *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec OpSaveHwAbi OpEepromHardwareTrace
  OpOutsideSaveCore OpSaveFileRestA OpSaveFileComplete40
  OpSaveFileMenu70 OpSaveFileMenu70B.
Local Open Scope Z_scope.
Local Ltac sf_nl := lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H; try (lazymatch goal with E : typeof _ = Tunion _ _ |- _ => cbn [typeof] in E; discriminate E end) end.

Local Lemma we_eval_offset_eq :
  forall (ge : genv) le m b_save ofs vof,
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    0 <= ofs -> ofs mod 8 = 0 -> ofs <= 512 ->
    le ! save_file._buffer = Some (Vptr b_save (Ptrofs.repr ofs)) ->
    eval_expr ge empty_env le m
      (Ebinop Oshr (Ecast (Ebinop Osub (Ecast (Etempvar save_file._buffer (tptr tvoid)) (tptr tuchar))
        (Ecast (Eaddrof (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
          (tptr (Tstruct save_file._SaveBuffer noattr))) (tptr tuchar)) tint) tuint)
        (Econst_int (Int.repr 3) tint) tuint) vof ->
    vof = Vint (Int.repr (ofs / 8)).
Proof.
  intros ge le m b_save ofs vof Hsv Hofs Hmod Hlt Hlb Hvof.
  inv Hvof; [| sf_nl].
  lazymatch goal with H : eval_expr _ _ _ _ (Ecast _ tuint) _ |- _ => inv H; [| sf_nl] end.
  lazymatch goal with H : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv H; [| sf_nl] end.
  lazymatch goal with H : eval_expr _ _ _ _ (Ecast (Etempvar _ _) _) _ |- _ => inv H; [| sf_nl];
    lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar save_file._buffer _) _ |- _ =>
      inv H2; [match goal with E : _ ! save_file._buffer = Some _ |- _ => rewrite Hlb in E; inv E end | sf_nl] end end.
  lazymatch goal with H : eval_expr _ _ _ _ (Ecast (Eaddrof _ _) _) _ |- _ => inv H; [| sf_nl];
    lazymatch goal with H2 : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv H2; [| sf_nl]; sf_nl end end.
  unfold empty_env in *; try (rewrite PTree.gempty in *; discriminate).
  match goal with E : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsv in E; inv E end.
  lazymatch goal with H : eval_expr _ _ _ _ (Econst_int (Int.repr 3) _) _ |- _ => inv H; [| sf_nl] end.
  lazymatch goal with H : sem_cast (Vptr _ _) _ (tptr tuchar) _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in H; rewrite ?obj_ptr64_false in H; inv H end.
  lazymatch goal with H : sem_cast (Vptr _ _) _ (tptr tuchar) _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in H; rewrite ?obj_ptr64_false in H; inv H end.
  lazymatch goal with H : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_sub classify_sub sizeof tuchar] in H; rewrite ?obj_ptr64_false in H; cbn in H; rewrite peq_true in H; inv H end.
  lazymatch goal with H : sem_cast _ _ tuint _ = Some _ |- _ => rewrite ?obj_ptr64_false in H; cbn [typeof sem_cast classify_cast] in H; inv H end.
  lazymatch goal with H : sem_binary_operation _ Oshr _ _ _ _ _ = Some _ |- _ =>
    rewrite ?obj_ptr64_false in H; cbn [typeof sem_binary_operation sem_shr sem_shift classify_shift] in H; change (Int.ltu (Int.repr 3) Int.iwordsize) with true in H; inv H end.
  rewrite ?obj_ptr64_false; cbn [sem_cast classify_cast sem_binary_operation sem_shr sem_shift classify_shift].
  cbn iota.
  change (Int.ltu (Int.repr 3) Int.iwordsize) with true.
  rewrite Ptrofs.sub_zero_l.
  rewrite Ptrofs.divs_one by (unfold Ptrofs.zwordsize, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize; rewrite ?obj_ptr64_false; cbn; lia).
  destruct (zle 1 Ptrofs.max_signed); [| exfalso; assert (Ptrofs.max_signed = 2147483647) by (unfold Ptrofs.max_signed, Ptrofs.half_modulus, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize; rewrite ?obj_ptr64_false; reflexivity); lia].
  clear - Hofs Hmod Hlt.
  cbn [proj_sumbool]; unfold Vptrofs; rewrite ?obj_ptr64_false; unfold sem_cast, classify_cast; cbn; rewrite ?obj_ptr64_false; cbn.
  change (Int.ltu (Int.repr 3) Int.iwordsize) with true; cbn.
  unfold Ptrofs.to_int; f_equal.
  rewrite Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia).
  unfold Int.shru; rewrite !Int.unsigned_repr by (pose proof ose_int_bounds as (? & ? & ?); lia).
  change (Int.unsigned (Int.repr 3)) with 3; rewrite Z.shiftr_div_pow2 by lia; reflexivity.
Qed.

Local Lemma we_eval_args4 :
  forall (ge : genv) le m b_save ofs len va,
    0 <= ofs -> ofs mod 8 = 0 -> ofs <= 512 ->
    le ! save_file._offset = Some (Vint (Int.repr (ofs / 8))) ->
    le ! save_file._buffer = Some (Vptr b_save (Ptrofs.repr ofs)) ->
    le ! save_file._size = Some (Vint (Int.repr len)) ->
    eval_exprlist ge empty_env le m
      [Eaddrof (Evar save_file._gSIEventMesgQueue (Tstruct save_file._OSMesgQueue_s noattr)) (tptr (Tstruct save_file._OSMesgQueue_s noattr));
       Etempvar save_file._offset tuint; Etempvar save_file._buffer (tptr tvoid); Etempvar save_file._size tint]
      [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] va ->
    exists mq, va = [mq; Vint (Int.repr (ofs / 8)); Vptr b_save (Ptrofs.repr ofs); Vint (Int.repr len)].
Proof.
  intros ge le m b_save ofs len va Hofs Hmod Hlt Hlo Hlb Hls Hargs.
  inversion Hargs as [| ? ? ? ? ? ? ? E1 C1 A2]; inversion A2 as [| ? ? ? ? ? ? ? E2 C2 A3];
  inversion A3 as [| ? ? ? ? ? ? ? E3 C3 A4]; inversion A4 as [| ? ? ? ? ? ? ? E4 C4 A5]; inv A5.
  inv E2; [match goal with E : _ ! save_file._offset = Some _ |- _ => rewrite Hlo in E; inv E end | sf_nl].
  inv E3; [match goal with E : _ ! save_file._buffer = Some _ |- _ => rewrite Hlb in E; inv E end | sf_nl].
  inv E4; [match goal with E : _ ! save_file._size = Some _ |- _ => rewrite Hls in E; inv E end | sf_nl].
  cbn [typeof sem_cast classify_cast] in C2, C3, C4; rewrite ?obj_ptr64_false in C2, C3, C4; inv C2; inv C3; inv C4.
  assert (Hz : Int.zero_ext 8 (Int.repr (ofs / 8)) = Int.repr (ofs / 8)).
  { unfold Int.zero_ext; rewrite Int.unsigned_repr by (pose proof (Z.div_mod ofs 8 ltac:(lia)); pose proof ose_int_bounds as (? & ? & ?); lia).
    rewrite Zbits.Zzero_ext_mod by lia; change (two_p 8) with 256; rewrite Z.mod_small by (pose proof (Z.div_mod ofs 8 ltac:(lia)); lia); reflexivity. }
  rewrite Hz; eexists; reflexivity.
Qed.

Local Ltac sf_dr := lazymatch goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
Local Lemma we_resolve_call :
  forall (ge : genv) fid fd le m vf ta tr cc fd',
    (exists b, Genv.find_symbol ge fid = Some b /\ Genv.find_funct_ptr ge b = Some fd) ->
    eval_expr ge empty_env le m (Evar fid (Tfunction ta tr cc)) vf ->
    Genv.find_funct ge vf = Some fd' -> fd' = fd.
Proof.
  intros ge fid fd le m vf ta tr cc fd' (b & Hs & Hf) Ha Hff.
  inv Ha; sf_dr; sf_nl; unfold empty_env in *; rewrite ?PTree.gempty in *; try discriminate.
  match goal with E : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs in E; inv E end.
  cbn in Hff; rewrite Hf in Hff; inv Hff; reflexivity.
Qed.

Local Lemma we_loop_run :
  forall (ge : genv) b_save b_sfm b_mmm bm b_pool m0 ofs len bw,
    spec_extcall_abi_ok ge b_save bm b_pool ->
    Genv.find_symbol ge save_file._osEepromLongWrite = Some bw ->
    Genv.find_funct_ptr ge bw = Some (External (EF_external "osEepromLongWrite"%string sg_eeprom_sf)
      [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default) ->
    0 <= ofs -> ofs mod 8 = 0 -> 0 <= len -> ofs + len <= 512 ->
    forall e la ma ta lb mb oa,
      exec_stmt function_entry2 ge e la ma
        (Sloop (Ssequence (Sset save_file._triesLeft (Ebinop Osub (Etempvar save_file._triesLeft tint) (Econst_int (Int.repr 1) tint) tint))
                 (Ssequence (Scall (Some save_file._t'2) (Evar save_file._osEepromLongWrite
                              (Tfunction (tptr (Tstruct save_file._OSMesgQueue_s noattr) :: tuchar :: tptr tuchar :: tint :: nil) tint cc_default))
                              (Eaddrof (Evar save_file._gSIEventMesgQueue (Tstruct save_file._OSMesgQueue_s noattr)) (tptr (Tstruct save_file._OSMesgQueue_s noattr)) ::
                               Etempvar save_file._offset tuint :: Etempvar save_file._buffer (tptr tvoid) :: Etempvar save_file._size tint :: nil))
                            (Sset save_file._status (Etempvar save_file._t'2 tint))))
               (Ssequence (Sifthenelse (Ebinop Ogt (Etempvar save_file._triesLeft tint) (Econst_int (Int.repr 0) tint) tint)
                            (Sset save_file._t'1 (Ecast (Ebinop One (Etempvar save_file._status tint) (Econst_int (Int.repr 0) tint) tint) tbool))
                            (Sset save_file._t'1 (Econst_int (Int.repr 0) tint)))
                          (Sifthenelse (Etempvar save_file._t'1 tint) Sskip Sbreak))) ta lb mb oa ->
      e = empty_env ->
      la ! save_file._offset = Some (Vint (Int.repr (ofs / 8))) ->
      la ! save_file._buffer = Some (Vptr b_save (Ptrofs.repr ofs)) ->
      la ! save_file._size = Some (Vint (Int.repr len)) ->
      forall epa epb, spec_eeprom_trace epa ta epb -> sf70_inv b_save b_sfm b_mmm m0 ma epa ->
      mb = ma /\ sf70_inv b_save b_sfm b_mmm m0 mb epb.
Proof.
  intros ge b_save b_sfm b_mmm bm b_pool m0 ofs len bw Habi Hsw Hfw Hofs Hmod Hlen Hhi e la ma ta lb mb oa Hsl.
  remember (Sloop _ _) as sl eqn:Esl; induction Hsl; try discriminate; injection Esl as Hs1 Hs2; subst; intros He0 Hlo Hlb Hls epa epb Htra Hia; subst e.
  - destruct (exec_seq_inv Hsl) as [(? & lx1 & mx1 & ? & -> & Htl & Hr3) | [Hne Htl]];
      [| destruct (exec_set_inv Htl) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_set_inv Htl) as (? & _ & -> & -> & -> & _).
    destruct (exec_seq_inv Hr3) as [(? & lx2 & mx2 & ? & -> & Hcw & Hst) | [Hne Hcw]];
      [| destruct (exec_call_inv Hcw) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_call_inv Hcw) as (? & ? & ? & vfW & vaW & fdW & vrW & HcfW & HaW & HargsW & HffW & _ & HfcW & -> & _).
    cbn [typeof classify_fun] in HcfW; inv HcfW.
    destruct (exec_set_inv Hst) as (? & _ & -> & -> & -> & _).
    pose proof (we_resolve_call _ _ _ _ _ _ _ _ _ _ (ex_intro _ bw (conj Hsw Hfw)) HaW HffW) as ->.
    inv HfcW; rewrite ?E0_left, ?E0_right in Htra;
      lazymatch goal with He : external_call _ _ _ _ _ _ _ |- _ =>
        eapply we_eval_args4 in HargsW as (mq & Hva);
          [ rewrite Hva in He; exact (sf70_eep_write_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Habi (ex_intro _ mq eq_refl) Hofs Hmod Hhi Hlen He Htra Hia)
          | exact Hofs | exact Hmod | lia
          | rewrite PTree.gso by discriminate; exact Hlo
          | rewrite PTree.gso by discriminate; exact Hlb
          | rewrite PTree.gso by discriminate; exact Hls ] end.
  - destruct (exec_seq_inv Hsl1) as [(? & lx1 & mx1 & ? & -> & Htl & Hr3) | [Hne Htl]];
      [| destruct (exec_set_inv Htl) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_set_inv Htl) as (? & _ & -> & -> & -> & _).
    destruct (exec_seq_inv Hr3) as [(? & lx2 & mx2 & ? & -> & Hcw & Hst) | [Hne Hcw]];
      [| destruct (exec_call_inv Hcw) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_call_inv Hcw) as (? & ? & ? & vfW & vaW & fdW & vrW & HcfW & HaW & HargsW & HffW & _ & HfcW & -> & _).
    cbn [typeof classify_fun] in HcfW; inv HcfW.
    destruct (exec_set_inv Hst) as (? & _ & -> & -> & -> & _).
    pose proof (we_resolve_call _ _ _ _ _ _ _ _ _ _ (ex_intro _ bw (conj Hsw Hfw)) HaW HffW) as ->.
    destruct (spec_eep_trace_app_inv _ _ _ _ Htra) as (ep1 & Ht1 & Ht23).
    rewrite ?E0_left, ?E0_right in Ht1; inv HfcW.
    lazymatch goal with He : external_call _ _ _ _ _ _ _ |- _ =>
      eapply we_eval_args4 in HargsW as (mq & Hva);
        [ rewrite Hva in He; destruct (sf70_eep_write_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Habi (ex_intro _ mq eq_refl) Hofs Hmod Hhi Hlen He Ht1 Hia) as [-> Hi1]
        | exact Hofs | exact Hmod | lia
        | rewrite PTree.gso by discriminate; exact Hlo
        | rewrite PTree.gso by discriminate; exact Hlb
        | rewrite PTree.gso by discriminate; exact Hls ] end.
    destruct (exec_seq_inv Hsl2) as [(? & lz & mz & ? & -> & Hi1s & Hi2s) | [Hne Hi1s]];
      [| destruct (exec_if_inv Hi1s) as (? & bb & _ & _ & Hbb); destruct bb; destruct (exec_set_inv Hbb) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_if_inv Hi1s) as (? & bb & _ & _ & Hbb); destruct bb.
    + destruct (exec_set_inv Hbb) as (? & _ & -> & -> & -> & _).
      destruct (exec_if_inv Hi2s) as (? & bb2 & _ & _ & Hbb2); destruct bb2;
        [inv Hbb2; try congruence; rewrite ?E0_left, ?E0_right in Ht23; inv Ht23; exact (conj eq_refl Hi1)
        | destruct (exec_break_inv Hbb2) as (-> & -> & -> & _); rewrite ?E0_left, ?E0_right in Ht23; inv Ht23; exact (conj eq_refl Hi1)].
    + destruct (exec_set_inv Hbb) as (? & _ & -> & -> & -> & _).
      destruct (exec_if_inv Hi2s) as (? & bb2 & _ & _ & Hbb2); destruct bb2;
        [inv Hbb2; try congruence; rewrite ?E0_left, ?E0_right in Ht23; inv Ht23; exact (conj eq_refl Hi1)
        | destruct (exec_break_inv Hbb2) as (-> & -> & -> & _); rewrite ?E0_left, ?E0_right in Ht23; inv Ht23; exact (conj eq_refl Hi1)].
  - destruct (exec_seq_inv Hsl1) as [(? & lx1 & mx1 & ? & -> & Htl & Hr3) | [Hne Htl]];
      [| destruct (exec_set_inv Htl) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_set_inv Htl) as (? & _ & -> & -> & -> & _).
    destruct (exec_seq_inv Hr3) as [(? & lx2 & mx2 & ? & -> & Hcw & Hst) | [Hne Hcw]];
      [| destruct (exec_call_inv Hcw) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_call_inv Hcw) as (? & ? & ? & vfW & vaW & fdW & vrW & HcfW & HaW & HargsW & HffW & _ & HfcW & -> & _).
    cbn [typeof classify_fun] in HcfW; inv HcfW.
    destruct (exec_set_inv Hst) as (? & _ & -> & -> & -> & _).
    pose proof (we_resolve_call _ _ _ _ _ _ _ _ _ _ (ex_intro _ bw (conj Hsw Hfw)) HaW HffW) as ->.
    destruct (spec_eep_trace_app_inv _ _ _ _ Htra) as (ep1 & Ht1 & Ht23).
    rewrite ?E0_left, ?E0_right in Ht1; inv HfcW.
    lazymatch goal with He : external_call _ _ _ _ _ _ _ |- _ =>
      eapply we_eval_args4 in HargsW as (mq & Hva);
        [ rewrite Hva in He; destruct (sf70_eep_write_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Habi (ex_intro _ mq eq_refl) Hofs Hmod Hhi Hlen He Ht1 Hia) as [-> Hi1]
        | exact Hofs | exact Hmod | lia
        | rewrite PTree.gso by discriminate; exact Hlo
        | rewrite PTree.gso by discriminate; exact Hlb
        | rewrite PTree.gso by discriminate; exact Hls ] end.
    destruct (exec_seq_inv Hsl2) as [(? & lz & mz & ? & -> & Hi1s & Hi2s) | [Hne Hi1s]];
      [| destruct (exec_if_inv Hi1s) as (? & bb & _ & _ & Hbb); destruct bb; destruct (exec_set_inv Hbb) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_if_inv Hi1s) as (? & bb & _ & _ & Hbb); destruct bb;
      (destruct (exec_set_inv Hbb) as (? & _ & -> & -> & -> & _);
       destruct (exec_if_inv Hi2s) as (? & bb2 & _ & _ & Hbb2); destruct bb2;
       [destruct (exec_skip_inv Hbb2) as (-> & -> & -> & _) | inv Hbb2];
       rewrite ?E0_left, ?E0_right in Ht23; exact (IHHsl3 eq_refl eq_refl
         (ltac:(cbn [set_opttemp]; rewrite !PTree.gso by discriminate; exact Hlo))
         (ltac:(cbn [set_opttemp]; rewrite !PTree.gso by discriminate; exact Hlb))
         (ltac:(cbn [set_opttemp]; rewrite !PTree.gso by discriminate; exact Hls)) _ _ Ht23 Hi1)).
Qed.

Local Fixpoint we_no_ret (s : statement) : bool :=
  match s with Sreturn _ | Sswitch _ _ | Slabel _ _ | Sgoto _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => we_no_ret a && we_no_ret b | _ => true end.

Local Lemma we_no_ret_exec : forall ge e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> we_no_ret s = true -> forall rv, out <> Out_return rv.
Proof.
  intros ge e le m s t le' m' out Hs; induction Hs; cbn; try discriminate; try (intros _ rv; discriminate).
  - intros Hnr rv; apply andb_prop in Hnr as [_ H2]; exact (IHHs2 H2 rv).
  - intros Hnr rv; apply andb_prop in Hnr as [H1 _]; exact (IHHs H1 rv).
  - intros Hnr rv; apply andb_prop in Hnr as [H1 H2]; destruct b; [exact (IHHs H1 rv) | exact (IHHs H2 rv)].
  - intros Hnr rv; apply andb_prop in Hnr as [H1 _]; lazymatch goal with Hb : out_break_or_return _ _ |- _ => inv Hb end; [discriminate | exact (False_ind _ (IHHs H1 _ eq_refl))].
  - intros Hnr rv; apply andb_prop in Hnr as [_ H2]; lazymatch goal with Hb : out_break_or_return _ _ |- _ => inv Hb end; [discriminate | exact (False_ind _ (IHHs2 H2 _ eq_refl))].
  - intros Hnr rv; exact (IHHs3 Hnr rv).
Qed.

Local Lemma we_loop_no_ret_normal : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Sloop s1 s2) t le' m' out ->
  we_no_ret s1 = true -> we_no_ret s2 = true -> out = Out_normal.
Proof.
  intros ge e le m s1 s2 t le' m' out Hs; remember (Sloop s1 s2) as sl eqn:Esl; induction Hs; try discriminate;
    injection Esl as Ha Hb; subst; intros H1 H2.
  - lazymatch goal with Hb : out_break_or_return _ _ |- _ => inv Hb end; [reflexivity | exact (False_ind _ (we_no_ret_exec _ _ _ _ _ _ _ _ _ Hs H1 _ eq_refl))].
  - lazymatch goal with Hb : out_break_or_return _ _ |- _ => inv Hb end; [reflexivity | exact (False_ind _ (we_no_ret_exec _ _ _ _ _ _ _ _ _ Hs2 H2 _ eq_refl))].
  - exact (IHHs3 eq_refl H1 H2).
Qed.

Lemma ptree_elements_singleton : forall (A : Type) (k : positive) (v : A),
  PTree.elements (PTree.set k v (PTree.empty A)) = [(k, v)].
Proof.
  intros A k v.
  destruct (PTree.elements (PTree.set k v (PTree.empty A))) as [| [k1 v1] [| [k2 v2] r]] eqn:El.
  - pose proof (PTree.elements_correct _ k (PTree.gss k v (PTree.empty A))) as Hin; rewrite El in Hin; inversion Hin.
  - assert (Hin : In (k1, v1) (PTree.elements (PTree.set k v (PTree.empty A)))) by (rewrite El; left; reflexivity).
    apply PTree.elements_complete in Hin; destruct (peq k1 k) as [-> | Hn];
      [rewrite PTree.gss in Hin; inv Hin; reflexivity | rewrite PTree.gso, PTree.gempty in Hin by exact Hn; discriminate].
  - pose proof (PTree.elements_keys_norepet (PTree.set k v (PTree.empty A))) as Hnd; rewrite El in Hnd; cbn in Hnd; inv Hnd.
    assert (Hin1 : In (k1, v1) (PTree.elements (PTree.set k v (PTree.empty A)))) by (rewrite El; left; reflexivity).
    assert (Hin2 : In (k2, v2) (PTree.elements (PTree.set k v (PTree.empty A)))) by (rewrite El; right; left; reflexivity).
    apply PTree.elements_complete in Hin1; apply PTree.elements_complete in Hin2.
    destruct (peq k1 k) as [-> | Hn1]; [| rewrite PTree.gso, PTree.gempty in Hin1 by exact Hn1; discriminate].
    destruct (peq k2 k) as [-> | Hn2]; [| rewrite PTree.gso, PTree.gempty in Hin2 by exact Hn2; discriminate].
    exfalso; apply H1; left; reflexivity.
Qed.

Lemma sf70_eval_files_ptr_env :
  forall ge e le m b_save tid fi k v, cenv_has_save_full ge ->
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    e ! save_file._gSaveBuffer = None ->
    le ! tid = Some (Vint (Int.repr fi)) -> 0 <= fi < 4 -> 0 <= k < 2 ->
    eval_expr ge e le m
      (Ebinop Oadd (Ederef (Ebinop Oadd
        (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files
          (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
        (Etempvar tid tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
        (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr k) tint) (tptr (Tstruct save_file._SaveFile noattr))) v ->
    v = Vptr b_save (Ptrofs.repr (112 * fi + 56 * k)).
Proof.
  intros ge e le m b_save tid fi k v (sb & sf & _ & _ & Hsb & Hsf & _ & _ & _ & _ & _ & _ & Hsf_sz & _ & _ & Hff & _) Hsv He0 Hfi Hf Hk He.
  inv He; [| sf_nl]; lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| sf_nl] end;
  lazymatch goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hd; sf_dr; sf_nl end;
  lazymatch goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv Ha; [| sf_nl] end;
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ => inv Ht; [match goal with E : _ ! tid = Some _ |- _ => rewrite Hfi in E; inv E end | sf_nl] end;
  lazymatch goal with Hf0 : eval_expr _ _ _ _ (Efield _ save_file._files _) _ |- _ => inv Hf0; sf_dr; sf_nl end;
  lazymatch goal with Hv : eval_expr _ _ _ _ (Evar save_file._gSaveBuffer _) _ |- _ => inv Hv; sf_dr; sf_nl end.
  all: try (rewrite He0 in *; discriminate).
  all: repeat match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
  all: repeat match goal with H : Genv.find_symbol _ _ = Some _ |- _ => first [ constr_eq H Hsv; fail | rewrite Hsv in H; inv H ] end.
  all: repeat match goal with H : (genv_cenv _) ! _ = Some _ |- _ => first [ constr_eq H Hsb; fail | constr_eq H Hsf; fail | (rewrite Hsb in H || rewrite Hsf in H); inv H ] end.
  all: repeat match goal with H : field_offset _ _ _ = _ |- _ => first [ constr_eq H Hff; fail | rewrite Hff in H; inv H ] end.
  all: repeat match goal with H : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof] in H; rewrite ?obj_ptr64_false, ?Hsf, ?Hsf_sz in H; cbn in H; inv H end.
  all: cbn [sizeof] in Hsf_sz; rewrite ?Hsf, ?Hsf_sz; f_equal; unfold Ptrofs.of_ints, Ptrofs.mul;
    rewrite !Int.signed_repr by (pose proof ose_int_bounds as (? & ? & ?); lia);
    rewrite ?Ptrofs.add_zero_l, ?Ptrofs.add_zero; repeat (rewrite Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia));
    rewrite !ose_ptrofs_add_repr; f_equal; lia.
Qed.

Lemma sf70_resolve_call_env :
  forall (ge : genv) e fid fd le m vf ta tr cc fd',
    e ! fid = None ->
    (exists b, Genv.find_symbol ge fid = Some b /\ Genv.find_funct_ptr ge b = Some fd) ->
    eval_expr ge e le m (Evar fid (Tfunction ta tr cc)) vf ->
    Genv.find_funct ge vf = Some fd' -> fd' = fd.
Proof.
  intros ge e fid fd le m vf ta tr cc fd' He0 (b & Hs & Hf) Ha Hff.
  inv Ha; sf_dr; sf_nl; try (rewrite He0 in *; discriminate).
  match goal with E : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs in E; inv E end.
  cbn in Hff; rewrite Hf in Hff; inv Hff; reflexivity.
Qed.

Lemma sf70_eval_sizeof_sf_env :
  forall ge e le m v, cenv_has_save_full ge ->
    eval_expr ge e le m (Esizeof (Tstruct save_file._SaveFile noattr) tuint) v ->
    v = Vint (Int.repr 56).
Proof.
  intros ge e le m v (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & _ & _ & _ & Hsz & _) He.
  inv He; [cbn [sizeof] in Hsz |- *; rewrite Hsf in Hsz |- *; cbn in Hsz |- *; rewrite Hsz; unfold Vptrofs; rewrite obj_ptr64_false; reflexivity | sf_nl].
Qed.

Lemma sf70_assign_gvar_schar_env :
  forall (ge : genv) e b_save b_sfm b_mmm m0 m m' eep gid bg og bfg v,
    e ! gid = None -> b_sfm <> b_save -> b_mmm <> b_save ->
    (gid = save_file._gSaveFileModified \/ gid = save_file._gMainMenuDataModified) ->
    Genv.find_symbol ge gid = Some (if Pos.eqb gid save_file._gSaveFileModified then b_sfm else b_mmm) ->
    (match v with Vptr _ _ => False | _ => True end) ->
    eval_lvalue ge e (PTree.empty val) m (Evar gid tschar) bg og bfg ->
    assign_loc ge tschar m bg og bfg v m' ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> sf70_inv b_save b_sfm b_mmm m0 m' eep.
Proof.
  intros ge e b_save b_sfm b_mmm m0 m m' eep gid bg og bfg v He0 Hsfm Hmmm Hgid Hgs Hnv Hl Ha Hi.
  inv Hl; [rewrite He0 in *; discriminate |].
  destruct Hgid as [-> | ->]; [rewrite Pos.eqb_refl in * | change (save_file._gMainMenuDataModified =? save_file._gSaveFileModified)%positive with false in *];
    match goal with E : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hgs in E; inv E end;
    eapply sf70_assign_int_step; try eassumption; [cbn; reflexivity | right; left; reflexivity | cbn; reflexivity | right; right; reflexivity].
Qed.

Lemma op_full70_write_eeprom_data :
  forall lp b_save b_sfm b_mmm bm b_pool m0 m m' ofs len t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    0 <= ofs -> ofs mod 8 = 0 -> 0 <= len -> ofs + len <= 512 ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_write_eeprom_data)
      [Vptr b_save (Ptrofs.repr ofs); Vint (Int.repr len)] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> m' = m /\ sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m0 m m' ofs len t vres eep eep' H70 Habi Hsv Hofs Hmod Hlen Hhi Htr Hfc Hinv.
  destruct (jrb_full70_resolves_save_ext3 lp H70) as (_ & _ & (bw & Hsw & Hfw)).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_write_eeprom_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  cbn [fn_body save_file.f_write_eeprom_data] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hs_st & Hr1) | [Hne Hs_st]];
    [| destruct (exec_set_inv Hs_st) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs_st) as (? & _ & -> & -> & -> & _).
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & -> & Hprobe_if & Hret) | [Hne Hprobe_if]];
    [| destruct (exec_seq_inv Hprobe_if) as [(? & ? & ? & ? & _ & Hs3 & Hif) | [_ Hs3]];
       [destruct (exec_if_inv Hif) as (? & bb & _ & _ & Hbb); destruct bb;
          [destruct (exec_seq_inv Hbb) as [(? & ? & ? & ? & _ & _ & Hr) | [_ Ht]]; [destruct (exec_seq_inv Hr) as [(? & ? & ? & ? & _ & _ & Hlp) | [_ Hf]]; [| destruct (exec_set_inv Hf) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))] | destruct (exec_set_inv Ht) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]
          | destruct (exec_skip_inv Hbb) as (_ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]
       | destruct (exec_set_inv Hs3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]].
  2: { (* Sloop body contains no Sreturn, so Sloop always exits with Out_normal *)
       exact (False_ind _ (Hne (we_loop_no_ret_normal _ _ _ _ _ _ _ _ _ _ Hlp ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)))). }
  inv Hret; clear H70.
  destruct (exec_seq_inv Hprobe_if) as [(? & le1a & m1a & ? & -> & Hs3 & Hif) | [Hne Hs3]];
    [| destruct (exec_set_inv Hs3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs3) as (? & _ & -> & -> & -> & _).
  destruct (exec_if_inv Hif) as (? & b_pr & _ & _ & Hbr).
  destruct b_pr; [| destruct (exec_skip_inv Hbr) as (-> & -> & -> & _); rewrite ?E0_left, ?E0_right in Htr; inv Htr; exact (conj eq_refl Hinv)].
  destruct (exec_seq_inv Hbr) as [(? & le3 & m3 & ? & -> & Htl & Hr2) | [Hne Htl]];
    [| destruct (exec_set_inv Htl) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Htl) as (? & _ & -> & -> & -> & _).
  destruct (exec_seq_inv Hr2) as [(? & le4 & m4 & ? & -> & Hofs_s & Hlp) | [Hne Hofs_s]];
    [| destruct (exec_set_inv Hofs_s) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hofs_s) as (vof & Hvof & -> & -> & -> & _).
  eapply we_eval_offset_eq in Hvof as Evof;
    [ rewrite Evof in Hlp; rewrite ?E0_left, ?E0_right in Htr;
      eapply (we_loop_run (globalenv lp) b_save b_sfm b_mmm bm b_pool m0 ofs len bw Habi Hsw Hfw Hofs Hmod Hlen Hhi _ _ _ _ _ _ _ Hlp eq_refl);
        [ apply PTree.gss | rewrite !PTree.gso by discriminate; reflexivity | rewrite !PTree.gso by discriminate; reflexivity | exact Htr | exact Hinv ]
    | exact Hsv | exact Hofs | exact Hmod | lia | rewrite !PTree.gso by discriminate; reflexivity ].
Qed.
