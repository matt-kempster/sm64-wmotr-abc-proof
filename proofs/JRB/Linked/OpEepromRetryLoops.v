(* ======================================================================= *)
(* OpEepromRetryLoops.v -- 4-Try Retry-Loop `ClightBigstep` Proofs for     *)
(* `save_file.f_{read,write}_eeprom_data` on `jrb_linked_full lp`          *)
(* (`#378` item 1, Part 2).                                                *)
(*                                                                         *)
(* Works for arbitrary `vargs` directly from plain hardware                *)
(* `OpSaveHwAbi.hw_osEepromLong{Read,Write}_abi_sf` + `eep_trace eep t     *)
(* eep'`, deriving `vbuf = Vptr b_save ofs` from `sem_sub` when            *)
(* `gEepromProbe <> 0`. ZERO `Admitted`, ZERO custom `Axiom`.              *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.

From SM64.Generated Require mario save_file.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull OpSaveChainAndFraming OpEepromHardwareTrace OpSaveHwAbi.

Local Open Scope Z_scope.

Fixpoint er_stmt_calls_only (Pset : ident -> expr -> Prop) (Pcall : option ident -> expr -> list expr -> Prop) (s : statement) : Prop :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn None => True
  | Sreturn (Some a) => a = Etempvar save_file._status tint
  | Sset id a => Pset id a
  | Scall opt fn args => Pcall opt fn args
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      er_stmt_calls_only Pset Pcall a /\ er_stmt_calls_only Pset Pcall b
  | _ => False
  end.

Lemma exec_stmt_eep_trace_inv :
  forall (ge : genv) (e : env)
         (P : temp_env -> mem -> (Z -> byte) -> Prop)
         (Pset : ident -> expr -> Prop)
         (Pcall : option ident -> expr -> list expr -> Prop),
    (forall le m eep id a v, P le m eep -> Pset id a -> eval_expr ge e le m a v -> P (PTree.set id v le) m eep) ->
    (forall le m eep eep' opt fn args tyargs tyres cc vf vargs fd t m' vres,
       P le m eep -> Pcall opt fn args ->
       classify_fun (typeof fn) = fun_case_f tyargs tyres cc ->
       eval_expr ge e le m fn vf -> eval_exprlist ge e le m args tyargs vargs ->
       Genv.find_funct ge vf = Some fd -> type_of_fundef fd = Tfunction tyargs tyres cc ->
       eval_funcall function_entry2 ge m fd vargs t m' vres ->
       eep_trace eep t eep' ->
       P (set_opttemp opt vres le) m' eep') ->
    (forall le m eep v, P le m eep -> le ! save_file._status = Some v -> v = Vundef \/ exists k, v = Vint k) ->
    forall le m s t le' m' out,
      exec_stmt function_entry2 ge e le m s t le' m' out ->
      er_stmt_calls_only Pset Pcall s ->
      forall eep eep', P le m eep -> eep_trace eep t eep' ->
      P le' m' eep' /\ match out with Out_return (Some (v, _)) => v = Vundef \/ exists k, v = Vint k | _ => True end.
Proof.
  intros ge e P Pset Pcall Hset Hcall Hret le m s t le' m' out Hex.
  induction Hex; intros Hok eep eep' HP Htr; cbn [er_stmt_calls_only] in Hok; try contradiction;
    try (inv Htr; split; [exact HP | exact I]).
  - inv Htr; split; [exact (Hset _ _ _ _ _ _ HP Hok H) | exact I].
  - split; [exact (Hcall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP Hok H H0 H1 H2 H3 H4 Htr) | exact I].
  - destruct Hok as [H1 H2]; destruct (eep_trace_app_inv _ _ _ _ Htr) as (ep1 & Ht1 & Ht2).
    destruct (IHHex1 Hset Hcall H1 eep ep1 HP Ht1) as [HP1 _].
    exact (IHHex2 Hset Hcall H2 ep1 eep' HP1 Ht2).
  - destruct Hok as [H1 _]; exact (IHHex Hset Hcall H1 eep eep' HP Htr).
  - destruct Hok as [H1 H2]; destruct b; [exact (IHHex Hset Hcall H1 eep eep' HP Htr) | exact (IHHex Hset Hcall H2 eep eep' HP Htr)].
  - inv Htr; split; [exact HP | subst; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._status _) _ |- _ => inv He; [eapply Hret; [exact HP | assumption] | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end].
  - destruct Hok as [H1 _]; destruct (IHHex Hset Hcall H1 eep eep' HP Htr) as [HP1 Ho1]; split; [exact HP1 | inv H; [exact I | exact Ho1]].
  - destruct Hok as [H1 H2]; destruct (eep_trace_app_inv _ _ _ _ Htr) as (ep1 & Ht1 & Ht2).
    destruct (IHHex1 Hset Hcall H1 eep ep1 HP Ht1) as [HP1 _];
      destruct (IHHex2 Hset Hcall H2 ep1 eep' HP1 Ht2) as [HP2 Ho2];
      split; [exact HP2 | inv H0; [exact I | exact Ho2]].
  - destruct Hok as [H1 H2]; destruct (eep_trace_app_inv _ _ _ _ Htr) as (ep1 & Ht1 & Ht23);
      destruct (eep_trace_app_inv _ _ _ _ Ht23) as (ep2 & Ht2 & Ht3).
    destruct (IHHex1 Hset Hcall H1 eep ep1 HP Ht1) as [HP1 _];
      destruct (IHHex2 Hset Hcall H2 ep1 ep2 HP1 Ht2) as [HP2 _];
      exact (IHHex3 Hset Hcall (conj H1 H2) ep2 eep' HP2 Ht3).
Qed.

Local Lemma er_full69_no_internal_save_exts_all4 :
  forallb (fun p => forallb (fun pd =>
    match snd pd with
    | Gfun (Internal _) =>
        negb (Pos.eqb (fst pd) save_file._bzero) &&
        negb (Pos.eqb (fst pd) save_file._bcopy) &&
        negb (Pos.eqb (fst pd) save_file._osEepromLongRead) &&
        negb (Pos.eqb (fst pd) save_file._osEepromLongWrite)
    | _ => true
    end) (prog_defs p)) jrb_full_tus = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem jrb_full69_resolves_save_externals :
  forall lp,
    jrb_linked_full lp ->
    (exists b, Genv.find_symbol (globalenv lp) save_file._bzero = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "bzero" sg_bzero_hw) [tptr tvoid; tuint] tvoid cc_default)) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._bcopy = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "bcopy" sg_bcopy_hw) [tptr tvoid; tptr tvoid; tuint] tvoid cc_default)) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._osEepromLongRead = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "osEepromLongRead" sg_eeprom_sf)
                 [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default)) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._osEepromLongWrite = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "osEepromLongWrite" sg_eeprom_sf)
                 [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default)).
Proof.
  intros lp Hfull.
  pose proof (jrb_full_LO_core_member lp save_file.prog Hfull
                ltac:(unfold jrb_core_tus, jrb_core_rest; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end)) as [Hlo _].
  assert (Hres : forall fid ef ta tr cc,
    (fid = save_file._bzero \/ fid = save_file._bcopy \/
     fid = save_file._osEepromLongRead \/ fid = save_file._osEepromLongWrite) ->
    (prog_defmap save_file.prog) ! fid = Some (Gfun (External ef ta tr cc)) ->
    exists b, Genv.find_symbol (globalenv lp) fid = Some b /\
              Genv.find_funct_ptr (globalenv lp) b = Some (External ef ta tr cc)).
  { intros fid ef ta tr cc Hfid Hdm.
    destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlg).
    pose proof (proj1 (Genv.find_def_symbol (program_of_program lp) fid gd') Hgd') as (b & Hs & Hf).
    inv Hlg; lazymatch goal with Hlf : linkorder (External _ _ _ _) _ |- _ => inv Hlf end;
      [exists b; split; [exact Hs | apply Genv.find_funct_ptr_iff; exact Hf] |].
    exfalso; lazymatch goal with Hdm_lp : (prog_defmap _) ! fid = Some (Gfun (Internal ?f2)) |- _ =>
      pose proof er_full69_no_internal_save_exts_all4 as Hall; rewrite forallb_forall in Hall;
      assert (Hinq : exists q, In q jrb_full_tus /\ (prog_defmap q) ! fid = Some (Gfun (Internal f2)))
        by (destruct (link_chain_internal_origin _ _ _ _ _ Hfull Hdm_lp) as [Hm0 | (q & Hq & Hqdm)];
            [exists mario.prog; split; [left; reflexivity | exact Hm0] | exists q; split; [right; exact Hq | exact Hqdm]]);
      destruct Hinq as (q & Hqin & Hqdm); specialize (Hall q Hqin); rewrite forallb_forall in Hall;
      specialize (Hall (fid, Gfun (Internal f2)) (in_prog_defmap (program_of_program q) fid Hqdm));
      cbn [fst snd] in Hall; rewrite !andb_true_iff in Hall; destruct Hall as [[[H1 H2] H3] H4];
      destruct Hfid as [-> | [-> | [-> | ->]]]; rewrite Pos.eqb_refl in *; discriminate end. }
  split; [eapply Hres; [left; reflexivity | vm_compute; reflexivity]
        | split; [eapply Hres; [right; left; reflexivity | vm_compute; reflexivity]
        | split; [eapply Hres; [right; right; left; reflexivity | vm_compute; reflexivity]
        | eapply Hres; [right; right; right; reflexivity | vm_compute; reflexivity]]]].
Qed.

Local Lemma er_eval_offset_expr :
  forall (ge : genv) le m b_save vbuf op_k v,
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    le ! save_file._buffer = Some vbuf ->
    (op_k = (Odiv, Int.repr 8) \/ op_k = (Oshr, Int.repr 3)) ->
    eval_expr ge empty_env le m
      (Ebinop (fst op_k)
        (Ecast (Ebinop Osub (Ecast (Etempvar save_file._buffer (tptr tvoid)) (tptr tuchar))
                           (Ecast (Eaddrof (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
                                           (tptr (Tstruct save_file._SaveBuffer noattr))) (tptr tuchar))
                           tint) tuint)
        (Econst_int (snd op_k) tint) tuint) v ->
    exists ofs ov, vbuf = Vptr b_save ofs /\ v = Vint ov.
Proof.
  intros ge le m b_save vbuf [op k] v Hsv Lb Hop Hev.
  inv Hev; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  lazymatch goal with Hc : eval_expr _ _ _ _ (Ecast _ tuint) _ |- _ =>
    inv Hc; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with Hsub : eval_expr _ _ _ _ (Ebinop Osub _ _ tint) _ |- _ =>
    inv Hsub; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with Hc1 : eval_expr _ _ _ _ (Ecast (Etempvar save_file._buffer _) _) _ |- _ =>
    inv Hc1; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with Ht1 : eval_expr _ _ _ _ (Etempvar save_file._buffer _) _ |- _ =>
    inv Ht1; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with E : le ! save_file._buffer = Some _ |- _ => rewrite Lb in E; inv E end.
  lazymatch goal with Hc2 : eval_expr _ _ _ _ (Ecast (Eaddrof _ _) _) _ |- _ =>
    inv Hc2; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with Ha2 : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ =>
    inv Ha2; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Evar save_file._gSaveBuffer _) _ _ _ |- _ =>
    inv Hl2; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate
             | lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsv in Hs; inv Hs end] end.
  lazymatch goal with Hsc2 : sem_cast (Vptr _ Ptrofs.zero) _ (tptr tuchar) _ = Some _ |- _ =>
    cbn [typeof sem_cast classify_cast Archi.ptr64] in Hsc2; inv Hsc2 end.
  lazymatch goal with Hsc1 : sem_cast ?vb (typeof (Etempvar save_file._buffer _)) (tptr tuchar) _ = Some _ |- _ =>
    unfold sem_cast in Hsc1; cbn [typeof classify_cast Archi.ptr64] in Hsc1; destruct vb; try discriminate; inv Hsc1 end;
  lazymatch goal with Hsb : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_sub in Hsb; cbn [typeof classify_sub Archi.ptr64 sizeof] in Hsb; try discriminate;
    lazymatch type of Hsb with context [eq_block ?b1 ?b2] => destruct (eq_block b1 b2) as [-> | Hne]; [| discriminate]; inv Hsb end end.
  lazymatch goal with Hsc3 : sem_cast _ (typeof (Ebinop Osub _ _ _)) tuint _ = Some _ |- _ =>
    cbn [typeof sem_cast classify_cast] in Hsc3; inv Hsc3 end.
  lazymatch goal with Hk : eval_expr _ _ _ _ (Econst_int _ tint) _ |- _ =>
    inv Hk; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  assert (H8 : Int.eq (Int.repr 8) Int.zero = false) by (vm_compute; reflexivity).
  assert (H3 : Int.ltu (Int.repr 3) Int.iwordsize = true) by (vm_compute; reflexivity).
  destruct Hop as [E | E]; inv E;
    lazymatch goal with Hb : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      unfold sem_binary_operation, sem_div, sem_shr, sem_binarith, sem_shift, sem_cast in Hb;
      cbn [typeof classify_binarith classify_shift classify_cast] in Hb;
      rewrite ?H8, ?H3 in Hb; inv Hb; eexists _, _; split; reflexivity end.
Qed.

Local Lemma er_eval_call_args_4 :
  forall (ge : genv) le m b_q b_save ofs vsz off_v vargs,
    Genv.find_symbol ge save_file._gSIEventMesgQueue = Some b_q ->
    le ! save_file._offset = Some (Vint off_v) ->
    le ! save_file._buffer = Some (Vptr b_save ofs) ->
    le ! save_file._size = Some vsz ->
    eval_exprlist ge empty_env le m
      [Eaddrof (Evar save_file._gSIEventMesgQueue (Tstruct save_file._OSMesgQueue_s noattr))
               (tptr (Tstruct save_file._OSMesgQueue_s noattr));
       Etempvar save_file._offset tuint;
       Etempvar save_file._buffer (tptr tvoid);
       Etempvar save_file._size tint]
      [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] vargs ->
    vargs = [Vptr b_q Ptrofs.zero; Vint (Int.zero_ext 8 off_v); Vptr b_save ofs; vsz].
Proof.
  intros ge le m b_q b_save ofs vsz off_v vargs Hq Lo Lb Ls Hal.
  inversion Hal as [| ? ? ? ? ? ? ? He1 Hc1 Hal2]; subst.
  inv He1; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar save_file._gSIEventMesgQueue _) _ _ _ |- _ =>
    inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate
            | lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hq in Hs; inv Hs end] end.
  cbn [typeof sem_cast classify_cast Archi.ptr64] in Hc1; inv Hc1.
  inversion Hal2 as [| ? ? ? ? ? ? ? He2 Hc2 Hal3]; subst.
  inv He2; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  lazymatch goal with E : le ! save_file._offset = Some _ |- _ => rewrite Lo in E; inv E end.
  cbn [typeof sem_cast classify_cast] in Hc2; inv Hc2.
  inversion Hal3 as [| ? ? ? ? ? ? ? He3 Hc3 Hal4]; subst.
  inv He3; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  lazymatch goal with E : le ! save_file._buffer = Some _ |- _ => rewrite Lb in E; inv E end.
  cbn [typeof sem_cast classify_cast Archi.ptr64] in Hc3; inv Hc3.
  inversion Hal4 as [| ? ? ? ? ? ? ? He4 Hc4 Hal5]; subst.
  inv He4; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  lazymatch goal with E : le ! save_file._size = Some _ |- _ => rewrite Ls in E; inv E end.
  cbn [typeof sem_cast classify_cast Archi.ptr64] in Hc4;
  lazymatch type of Hc4 with sem_cast ?vz _ _ _ = _ => destruct vz; try discriminate; inv Hc4 end;
  inversion Hal5; subst; reflexivity.
Qed.

Local Lemma er_resolve_call_var :
  forall (ge : genv) id b fd le m ta tr cc vf fd',
    Genv.find_symbol ge id = Some b ->
    Genv.find_funct_ptr ge b = Some fd ->
    eval_expr ge empty_env le m (Evar id (Tfunction ta tr cc)) vf ->
    Genv.find_funct ge vf = Some fd' ->
    fd' = fd.
Proof.
  intros ge id b fd le m ta tr cc vf fd' Hs Hf Hev Hff.
  inv Hev; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |].
  lazymatch goal with Hs' : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs in Hs'; inv Hs' end.
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    cbn [access_mode] in *; try discriminate;
    unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [rewrite Hf in Hff; inv Hff; reflexivity | contradiction].
Qed.

Local Lemma er_outcome_int_no_blk :
  forall out vres m,
    match out with Out_return (Some (v, _)) => v = Vundef \/ exists k, v = Vint k | _ => True end ->
    outcome_result_value out tint vres m ->
    forall b0, val_no_blk b0 vres.
Proof.
  intros out vres m Ho Hrv b0; destruct out as [| | | [[v ty]|]]; cbn in Hrv;
    try (destruct Hrv as [_ ->]; exact I); try contradiction.
  destruct Hrv as [_ Hrv]; destruct Ho as [-> | [k ->]]; unfold sem_cast in Hrv; cbn [classify_cast] in Hrv;
    destruct ty; cbn in Hrv; try discriminate;
    repeat match goal with H : context [match ?x with _ => _ end] |- _ => destruct x; try discriminate end;
    repeat match goal with H : Some _ = Some _ |- _ => inv H end;
    unfold Val.of_bool; try destruct (Int.eq _ _); exact I.
Qed.

(** **4-TRY RETRY LOOP PROOF FOR `save_file.f_read_eeprom_data`** (ARBITRARY `vargs`!). *)
Theorem op_read_eeprom_data_hw_trace_preserves_both :
  forall (ge : genv) b_save b_q b_er eep eep' vargs m t m' vres,
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol ge save_file._gSIEventMesgQueue = Some b_q ->
    Genv.find_symbol ge save_file._osEepromLongRead = Some b_er ->
    Genv.find_funct_ptr ge b_er = Some
      (External (EF_external "osEepromLongRead" sg_eeprom_sf)
         [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default) ->
    hw_osEepromLongRead_abi_sf ge b_save ->
    eep_jrb_star3_bit0 eep ->
    eep_trace eep t eep' ->
    ram_all4_jrb_star3_bit0 b_save m ->
    eval_funcall function_entry2 ge m (Internal save_file.f_read_eeprom_data) vargs t m' vres ->
    eep' = eep /\
    eep_jrb_star3_bit0 eep' /\
    ram_all4_jrb_star3_bit0 b_save m' /\
    Mem.nextblock m' = Mem.nextblock m /\
    (forall b0, mem_no_blk_ptr b0 m -> mem_no_blk_ptr b0 m') /\
    (forall b0, val_no_blk b0 vres) /\
    Mem.unchanged_on (fun b _ => b <> b_save) m m'.
Proof.
  intros ge b_save b_q b_er eep eep' vargs m t m' vres Hsv Hq Hs_er Hf_er Habi Heep Htr Hram Hfc.
  inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars save_file.f_read_eeprom_data] in Hal; inversion Hal; clear Hal; subst e m1 end.
  destruct vargs as [| vbuf [| vsz [|]]]; cbn [fn_params fn_temps save_file.f_read_eeprom_data bind_parameter_temps create_undef_temps] in *; try discriminate.
  lazymatch goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env empty_env PTree.elements map Mem.free_list] in Hfr; inversion Hfr; clear Hfr; subst m2 end.
  set (P := fun (le : temp_env) (mx : mem) (ep : Z -> byte) =>
    ep = eep /\ le ! save_file._buffer = Some vbuf /\ le ! save_file._size = Some vsz /\
    (forall v, le ! save_file._offset = Some v -> v = Vundef \/ exists ofs ov, vbuf = Vptr b_save ofs /\ v = Vint ov) /\
    (forall v, le ! save_file._status = Some v -> v = Vundef \/ exists k, v = Vint k) /\
    (forall v, le ! save_file._t'2 = Some v -> v = Vundef \/ exists k, v = Vint k) /\
    ram_all4_jrb_star3_bit0 b_save mx /\ Mem.nextblock mx = Mem.nextblock m /\
    (forall b0, mem_no_blk_ptr b0 m -> mem_no_blk_ptr b0 mx) /\
    Mem.unchanged_on (fun b _ => b <> b_save) m mx).
  set (Pset := fun (id : ident) (a : expr) =>
    id <> save_file._buffer /\ id <> save_file._size /\ id <> save_file._t'2 /\
    (id = save_file._status -> a = Econst_int Int.zero tint \/ a = Etempvar save_file._t'2 tint) /\
    (id = save_file._offset ->
      a = Ebinop Odiv (Ecast (Ebinop Osub (Ecast (Etempvar save_file._buffer (tptr tvoid)) (tptr tuchar))
            (Ecast (Eaddrof (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
                            (tptr (Tstruct save_file._SaveBuffer noattr))) (tptr tuchar)) tint) tuint)
            (Econst_int (Int.repr 8) tint) tuint)).
  set (Pcall := fun (opt : option ident) (fn : expr) (args : list expr) =>
    opt = Some save_file._t'2 /\
    fn = Evar save_file._osEepromLongRead
           (Tfunction [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default) /\
    args = [Eaddrof (Evar save_file._gSIEventMesgQueue (Tstruct save_file._OSMesgQueue_s noattr))
                    (tptr (Tstruct save_file._OSMesgQueue_s noattr));
            Etempvar save_file._offset tuint; Etempvar save_file._buffer (tptr tvoid); Etempvar save_file._size tint]).
  assert (Hinv : P le2 m' eep' /\ match out with Out_return (Some (v, _)) => v = Vundef \/ exists k, v = Vint k | _ => True end).
  { eapply (exec_stmt_eep_trace_inv ge empty_env P Pset Pcall); [| | | eassumption | | | exact Htr].
    - intros le mx ep id a v (-> & Lb & Ls & Lo & Lst & Lt2 & Hr & Enb & Hnb & Hu) (Hnbuf & Hnsz & Hnt2 & Hst & Hof) Hev.
      split; [reflexivity | split; [rewrite PTree.gso by exact (not_eq_sym Hnbuf); exact Lb | split; [rewrite PTree.gso by exact (not_eq_sym Hnsz); exact Ls | split; [| split; [| split; [| split; [exact Hr | split; [exact Enb | split; [exact Hnb | exact Hu]]]]]]]]].
      + intros w Ew; destruct (peq id save_file._offset) as [-> | Hno];
          [rewrite PTree.gss in Ew; inv Ew; right; rewrite (Hof eq_refl) in Hev; exact (er_eval_offset_expr _ _ _ _ _ (Odiv, Int.repr 8) _ Hsv Lb (or_introl eq_refl) Hev)
          | rewrite PTree.gso in Ew by exact (not_eq_sym Hno); exact (Lo w Ew)].
      + intros w Ew; destruct (peq id save_file._status) as [-> | Hns];
          [rewrite PTree.gss in Ew; inv Ew; destruct (Hst eq_refl) as [-> | ->];
            (inv Hev; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end]);
            [right; eexists; reflexivity | eapply Lt2; eassumption]
          | rewrite PTree.gso in Ew by exact (not_eq_sym Hns); exact (Lst w Ew)].
      + intros w Ew; rewrite PTree.gso in Ew by exact (not_eq_sym Hnt2); exact (Lt2 w Ew).
    - intros le mx ep ep1 opt fn args tyargs tyres cc vf va fd t0 my vr (-> & Lb & Ls & Lo & Lst & Lt2 & Hr & Enb & Hnb & Hu) (-> & -> & ->) Hcf Hvf Hal Hff Htf Hfc0 Htr0.
      pose proof (er_resolve_call_var _ _ _ _ _ _ _ _ _ _ _ Hs_er Hf_er Hvf Hff) as ->.
      cbn [classify_fun typeof] in Hcf; inv Hcf.
      assert (Hoff : exists ofs ov, vbuf = Vptr b_save ofs /\ le ! save_file._offset = Some (Vint ov)).
      { inversion Hal as [| ? ? ? ? ? ? ? _ _ Hal2]; subst; inversion Hal2 as [| ? ? ? ? ? ? ? He2 Hc2 _]; subst.
        inv He2; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
        destruct (Lo _ ltac:(eassumption)) as [-> | (ofs & ov & -> & ->)]; [discriminate Hc2 | exists ofs, ov; split; [reflexivity | assumption]]. }
      destruct Hoff as (ofs & ov & -> & Lov).
      pose proof (er_eval_call_args_4 _ _ _ _ _ _ _ _ _ Hq Lov Lb Ls Hal) as ->.
      destruct (Habi b_er _ mx t0 vr my Hs_er Hfc0)
        as ([st_ret ->] & Enb0 & [[-> ->] | (bq' & addr' & ofs' & vsz' & bs & st & Eargs & -> & Hu0 & Hdst)]);
        [| inv Eargs].
      + inv Htr0; cbn [set_opttemp]; split; [reflexivity | split; [rewrite PTree.gso by discriminate; exact Lb | split; [rewrite PTree.gso by discriminate; exact Ls | split; [intros w Ew; rewrite PTree.gso in Ew by discriminate; exact (Lo w Ew) | split; [intros w Ew; rewrite PTree.gso in Ew by discriminate; exact (Lst w Ew) | split; [intros w Ew; rewrite PTree.gss in Ew; inv Ew; right; eauto | split; [exact Hr | split; [exact Enb | split; [exact Hnb | exact Hu]]]]]]]]].
      + inv Htr0; [| lazymatch goal with H : _ <> _ /\ _ |- _ => destruct H as [Hne _]; exfalso; exact (Hne eq_refl) end].
        lazymatch goal with H : evint_bytes _ = evint_bytes _ |- _ => apply evint_bytes_inj in H; subst end.
        lazymatch goal with Ht : eep_trace _ nil _ |- _ => inv Ht end.
        cbn [set_opttemp]; split; [reflexivity | split; [rewrite PTree.gso by discriminate; exact Lb | split; [rewrite PTree.gso by discriminate; exact Ls | split; [intros w Ew; rewrite PTree.gso in Ew by discriminate; exact (Lo w Ew) | split; [intros w Ew; rewrite PTree.gso in Ew by discriminate; exact (Lst w Ew) | split; [intros w Ew; rewrite PTree.gss in Ew; inv Ew; right; eauto | split; [| split; [congruence | split]]]]]]]].
        * eapply osEepromLongRead_hw_preserves_ram_star3_bit0; [exact Heep | exact Hr | eassumption | exact Hu0 | exact Hdst].
        * intros b0 Hm0; apply mem_no_blk_ptr_from_1byte; intros b o mv Hlb'.
          destruct (peq b b_save) as [-> | Hne];
            [destruct (Z_le_gt_dec (8 * Int.unsigned (Int.zero_ext 8 ov)) o) as [Hlo | Hlo];
              [destruct (Z_lt_ge_dec o (8 * Int.unsigned (Int.zero_ext 8 ov) + Z.of_nat (List.length bs))) as [Hhi | Hhi] |] |];
            try (eapply (Hnb b0 Hm0); [eapply loadbytes_1_unchanged_rev; [exact Hu0 | exact Enb0 | | exact Hlb'] | left; reflexivity];
                 first [left; exact Hne | right; left; lia | right; right; lia]).
          pose proof (Hdst (Z.to_nat (o - 8 * Int.unsigned (Int.zero_ext 8 ov))) ltac:(lia)) as Hd.
          replace (8 * Int.unsigned (Int.zero_ext 8 ov) + Z.of_nat (Z.to_nat (o - 8 * Int.unsigned (Int.zero_ext 8 ov)))) with o in Hd by lia.
          rewrite Hd in Hlb'; inv Hlb'; exact I.
        * eapply Mem.unchanged_on_trans; [exact Hu | eapply Mem.unchanged_on_implies; [exact Hu0 | intros b o Hne _; left; exact Hne]].
    - intros le mx ep v (_ & _ & _ & _ & Lst & _); exact (Lst v).
    - cbn [fn_body save_file.f_read_eeprom_data er_stmt_calls_only]; unfold Pset, Pcall;
        repeat split; try discriminate; try reflexivity; intro E; first [discriminate E | left; reflexivity | right; reflexivity | reflexivity].
    - split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [| split; [| split; [| split; [exact Hram | split; [reflexivity | split; [intros b0 H0; exact H0 | apply Mem.unchanged_on_refl]]]]]]]]];
        intros w Ew; repeat rewrite PTree.gso in Ew by discriminate; rewrite PTree.gss in Ew; inv Ew; left; reflexivity. }
  destruct Hinv as [(-> & _ & _ & _ & _ & _ & Hr' & Enb' & Hnb' & Hu') Hout].
  split; [reflexivity | split; [exact Heep | split; [exact Hr' | split; [exact Enb' | split; [exact Hnb' | split; [exact (er_outcome_int_no_blk _ _ _ Hout ltac:(eassumption)) | exact Hu']]]]]].
Qed.

(** **4-TRY RETRY LOOP PROOF FOR `save_file.f_write_eeprom_data`** (ARBITRARY `vargs`!). *)
Theorem op_write_eeprom_data_hw_trace_preserves_both :
  forall (ge : genv) b_save b_q b_ew eep eep' vargs m t m' vres,
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol ge save_file._gSIEventMesgQueue = Some b_q ->
    Genv.find_symbol ge save_file._osEepromLongWrite = Some b_ew ->
    Genv.find_funct_ptr ge b_ew = Some
      (External (EF_external "osEepromLongWrite" sg_eeprom_sf)
         [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default) ->
    hw_osEepromLongWrite_abi_sf ge b_save ->
    eep_jrb_star3_bit0 eep ->
    eep_trace eep t eep' ->
    ram_all4_jrb_star3_bit0 b_save m ->
    eval_funcall function_entry2 ge m (Internal save_file.f_write_eeprom_data) vargs t m' vres ->
    eep_jrb_star3_bit0 eep' /\
    ram_all4_jrb_star3_bit0 b_save m' /\
    m' = m /\
    (forall b0, val_no_blk b0 vres).
Proof.
  intros ge b_save b_q b_ew eep eep' vargs m t m' vres Hsv Hq Hs_ew Hf_ew Habi Heep Htr Hram Hfc.
  inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars save_file.f_write_eeprom_data] in Hal; inversion Hal; clear Hal; subst e m1 end.
  destruct vargs as [| vbuf [| vsz [|]]]; cbn [fn_params fn_temps save_file.f_write_eeprom_data bind_parameter_temps create_undef_temps] in *; try discriminate.
  lazymatch goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env empty_env PTree.elements map Mem.free_list] in Hfr; inversion Hfr; clear Hfr; subst m2 end.
  set (P := fun (le : temp_env) (mx : mem) (ep : Z -> byte) =>
    mx = m /\ le ! save_file._buffer = Some vbuf /\ le ! save_file._size = Some vsz /\
    (forall v, le ! save_file._offset = Some v -> v = Vundef \/ exists ofs ov, vbuf = Vptr b_save ofs /\ v = Vint ov) /\
    (forall v, le ! save_file._status = Some v -> v = Vundef \/ exists k, v = Vint k) /\
    (forall v, le ! save_file._t'2 = Some v -> v = Vundef \/ exists k, v = Vint k) /\
    eep_jrb_star3_bit0 ep).
  set (Pset := fun (id : ident) (a : expr) =>
    id <> save_file._buffer /\ id <> save_file._size /\ id <> save_file._t'2 /\
    (id = save_file._status -> a = Econst_int Int.one tint \/ a = Etempvar save_file._t'2 tint) /\
    (id = save_file._offset ->
      a = Ebinop Oshr (Ecast (Ebinop Osub (Ecast (Etempvar save_file._buffer (tptr tvoid)) (tptr tuchar))
            (Ecast (Eaddrof (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
                            (tptr (Tstruct save_file._SaveBuffer noattr))) (tptr tuchar)) tint) tuint)
            (Econst_int (Int.repr 3) tint) tuint)).
  set (Pcall := fun (opt : option ident) (fn : expr) (args : list expr) =>
    opt = Some save_file._t'2 /\
    fn = Evar save_file._osEepromLongWrite
           (Tfunction [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default) /\
    args = [Eaddrof (Evar save_file._gSIEventMesgQueue (Tstruct save_file._OSMesgQueue_s noattr))
                    (tptr (Tstruct save_file._OSMesgQueue_s noattr));
            Etempvar save_file._offset tuint; Etempvar save_file._buffer (tptr tvoid); Etempvar save_file._size tint]).
  assert (Hinv : P le2 m' eep' /\ match out with Out_return (Some (v, _)) => v = Vundef \/ exists k, v = Vint k | _ => True end).
  { eapply (exec_stmt_eep_trace_inv ge empty_env P Pset Pcall); [| | | eassumption | | | exact Htr].
    - intros le mx ep id a v (-> & Lb & Ls & Lo & Lst & Lt2 & Hep) (Hnbuf & Hnsz & Hnt2 & Hst & Hof) Hev.
      repeat split; try assumption; [rewrite PTree.gso by exact (not_eq_sym Hnbuf); exact Lb | rewrite PTree.gso by exact (not_eq_sym Hnsz); exact Ls | | |].
      + intros w Ew; destruct (peq id save_file._offset) as [-> | Hno];
          [rewrite PTree.gss in Ew; inv Ew; right; rewrite (Hof eq_refl) in Hev; exact (er_eval_offset_expr _ _ _ _ _ (Oshr, Int.repr 3) _ Hsv Lb (or_intror eq_refl) Hev)
          | rewrite PTree.gso in Ew by exact (not_eq_sym Hno); exact (Lo w Ew)].
      + intros w Ew; destruct (peq id save_file._status) as [-> | Hns];
          [rewrite PTree.gss in Ew; inv Ew; destruct (Hst eq_refl) as [-> | ->];
            (inv Hev; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end]);
            [right; eexists; reflexivity | eapply Lt2; eassumption]
          | rewrite PTree.gso in Ew by exact (not_eq_sym Hns); exact (Lst w Ew)].
      + intros w Ew; rewrite PTree.gso in Ew by exact (not_eq_sym Hnt2); exact (Lt2 w Ew).
    - intros le mx ep ep1 opt fn args tyargs tyres cc vf va fd t0 my vr (-> & Lb & Ls & Lo & Lst & Lt2 & Hep) (-> & -> & ->) Hcf Hvf Hal Hff Htf Hfc0 Htr0.
      pose proof (er_resolve_call_var _ _ _ _ _ _ _ _ _ _ _ Hs_ew Hf_ew Hvf Hff) as ->.
      cbn [classify_fun typeof] in Hcf; inv Hcf.
      assert (Hoff : exists ofs ov, vbuf = Vptr b_save ofs /\ le ! save_file._offset = Some (Vint ov)).
      { inversion Hal as [| ? ? ? ? ? ? ? _ _ Hal2]; subst; inversion Hal2 as [| ? ? ? ? ? ? ? He2 Hc2 _]; subst.
        inv He2; [| lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
        destruct (Lo _ ltac:(eassumption)) as [-> | (ofs & ov & -> & ->)]; [discriminate Hc2 | exists ofs, ov; split; [reflexivity | assumption]]. }
      destruct Hoff as (ofs & ov & -> & Lov).
      pose proof (er_eval_call_args_4 _ _ _ _ _ _ _ _ _ Hq Lov Lb Ls Hal) as ->.
      destruct (Habi b_ew _ m t0 vr my Hs_ew Hfc0)
        as ([st_ret ->] & -> & [-> | (bq' & addr' & ofs' & vsz' & bs & st & Eargs & -> & Hsrc)]);
        [| inv Eargs].
      + inv Htr0; cbn [set_opttemp]; repeat split; try assumption;
          [rewrite PTree.gso by discriminate; exact Lb | rewrite PTree.gso by discriminate; exact Ls
          | intros w Ew; rewrite PTree.gso in Ew by discriminate; exact (Lo w Ew)
          | intros w Ew; rewrite PTree.gso in Ew by discriminate; exact (Lst w Ew)
          | intros w Ew; rewrite PTree.gss in Ew; inv Ew; right; eauto].
      + inv Htr0; [| lazymatch goal with H : _ <> _ /\ _ |- _ => destruct H as [_ Hne]; exfalso; exact (Hne eq_refl) end].
        lazymatch goal with H : evint_bytes _ = evint_bytes _ |- _ => apply evint_bytes_inj in H; subst end.
        lazymatch goal with Ht : eep_trace _ nil _ |- _ => inv Ht end.
        cbn [set_opttemp]; repeat split;
          [rewrite PTree.gso by discriminate; exact Lb | rewrite PTree.gso by discriminate; exact Ls
          | intros w Ew; rewrite PTree.gso in Ew by discriminate; exact (Lo w Ew)
          | intros w Ew; rewrite PTree.gso in Ew by discriminate; exact (Lst w Ew)
          | intros w Ew; rewrite PTree.gss in Ew; inv Ew; right; eauto
          | eapply eep_write_aligned_preserves_star3_bit0; [exact Hep | exact Hram | exact Hsrc]].
    - intros le mx ep v (_ & _ & _ & _ & Lst & _); exact (Lst v).
    - cbn [fn_body save_file.f_write_eeprom_data er_stmt_calls_only]; unfold Pset, Pcall;
        repeat split; try discriminate; try reflexivity; intro E; first [discriminate E | left; reflexivity | right; reflexivity | reflexivity].
    - repeat split; try assumption; try reflexivity;
        intros w Ew; repeat rewrite PTree.gso in Ew by discriminate; rewrite PTree.gss in Ew; inv Ew; left; reflexivity. }
  destruct Hinv as [(-> & _ & _ & _ & _ & _ & Hep') Hout].
  split; [exact Hep' | split; [exact Hram | split; [reflexivity | exact (er_outcome_int_no_blk _ _ _ Hout ltac:(eassumption))]]].
Qed.

Definition op_eeprom_retry_loops_certified :=
  ( jrb_full69_resolves_save_externals,
    op_read_eeprom_data_hw_trace_preserves_both,
    op_write_eeprom_data_hw_trace_preserves_both ).
