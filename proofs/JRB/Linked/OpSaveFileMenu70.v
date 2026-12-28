(* ======================================================================= *)
(* OpSaveFileMenu70.v -- 70-TU `jrb_linked_full_70` Save-File Frame,       *)
(* External Resolution, and Pure Helper Operational Proofs (supporting     *)
(* `OpSaveFile40OnFull70.v`, Remaining_2).                                *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia Classical_Prop.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.
From SM64.Generated Require mario save_file level_main_scripts.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveHwAbi OpEepromHardwareTrace
  OpEepromRetryLoops OpOutsideSaveCore OpSaveFileRestA OpSaveFileComplete40
  OpSaveFile40Resolve69.
Local Open Scope Z_scope.

(* 1. 70-TU `save_file` Linking, Struct Layout & Resolution *)
Lemma jrb_full70_LO_save_file : forall lp, jrb_linked_full_70 lp -> linkorder save_file.prog lp.
Proof.
  intros lp H70. destruct (jrb_linked_full_70_prefix lp H70) as (lp69 & H69 & Hlo69).
  refine (linkorder_trans _ _ _ (jrb_full_LO_core_member lp69 save_file.prog H69 _) Hlo69).
  unfold jrb_core_tus, jrb_core_rest. cbn [In].
  repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end.
Qed.

Local Definition r70_fo_eq (ce : composite_env) (f : ident) (ms : members) (o : Z) : bool :=
  match field_offset ce f ms with OK (o', Full) => Z.eqb o' o | _ => false end.

Local Lemma r70_fo_eq_ok : forall ce f ms o,
  r70_fo_eq ce f ms o = true -> field_offset ce f ms = OK (o, Full).
Proof.
  intros ce f ms o H; unfold r70_fo_eq in H; destruct (field_offset ce f ms) as [[o' []]|] eqn:E; try discriminate.
  apply Z.eqb_eq in H; subst o'; reflexivity.
Qed.

Local Definition r70_check_cenv (ce : composite_env) : bool :=
  match ce ! save_file._SaveBuffer, ce ! save_file._SaveFile,
        ce ! save_file._MainMenuSaveData, ce ! save_file._SaveBlockSignature with
  | Some sb, Some sf, Some mm, Some sg =>
      match co_su sb, co_su sf, co_su mm, co_su sg with
      | Struct, Struct, Struct, Struct =>
          complete_members ce (co_members sb) && complete_members ce (co_members sf) &&
          complete_members ce (co_members mm) && complete_members ce (co_members sg) &&
          Z.eqb (co_sizeof sb) 512 && Z.eqb (co_sizeof sf) 56 &&
          Z.eqb (co_sizeof mm) 32 && Z.eqb (co_sizeof sg) 4 &&
          r70_fo_eq ce save_file._files (co_members sb) 0 && r70_fo_eq ce save_file._menuData (co_members sb) 448 &&
          r70_fo_eq ce save_file._capLevel (co_members sf) 0 && r70_fo_eq ce save_file._capArea (co_members sf) 1 &&
          r70_fo_eq ce save_file._capPos (co_members sf) 2 && r70_fo_eq ce save_file._flags (co_members sf) 8 &&
          r70_fo_eq ce save_file._courseStars (co_members sf) 12 && r70_fo_eq ce save_file._courseCoinScores (co_members sf) 37 &&
          r70_fo_eq ce save_file._coinScoreAges (co_members mm) 0 && r70_fo_eq ce save_file._soundMode (co_members mm) 16 &&
          r70_fo_eq ce save_file._magic (co_members sg) 0 && r70_fo_eq ce save_file._chksum (co_members sg) 2
      | _, _, _, _ => false end
  | _, _, _, _ => false end.

Local Lemma r70_cenv_ok : r70_check_cenv (prog_comp_env save_file.prog) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma jrb_full70_has_save_cenv :
  forall lp, jrb_linked_full_70 lp -> cenv_has_save_full (globalenv lp).
Proof.
  intros lp H70; pose proof (jrb_full70_LO_save_file lp H70) as LO.
  assert (Hok : forall ce, r70_check_cenv ce = true -> exists sb sf mm sg,
      ce ! save_file._SaveBuffer = Some sb /\ ce ! save_file._SaveFile = Some sf /\
      ce ! save_file._MainMenuSaveData = Some mm /\ ce ! save_file._SaveBlockSignature = Some sg /\
      co_su sb = Struct /\ co_su sf = Struct /\ co_su mm = Struct /\ co_su sg = Struct /\
      complete_members ce (co_members sb) = true /\ complete_members ce (co_members sf) = true /\
      complete_members ce (co_members mm) = true /\ complete_members ce (co_members sg) = true /\
      co_sizeof sb = 512 /\ co_sizeof sf = 56 /\ co_sizeof mm = 32 /\ co_sizeof sg = 4 /\
      field_offset ce save_file._files (co_members sb) = OK (0, Full) /\ field_offset ce save_file._menuData (co_members sb) = OK (448, Full) /\
      field_offset ce save_file._capLevel (co_members sf) = OK (0, Full) /\ field_offset ce save_file._capArea (co_members sf) = OK (1, Full) /\
      field_offset ce save_file._capPos (co_members sf) = OK (2, Full) /\ field_offset ce save_file._flags (co_members sf) = OK (8, Full) /\
      field_offset ce save_file._courseStars (co_members sf) = OK (12, Full) /\ field_offset ce save_file._courseCoinScores (co_members sf) = OK (37, Full) /\
      field_offset ce save_file._coinScoreAges (co_members mm) = OK (0, Full) /\ field_offset ce save_file._soundMode (co_members mm) = OK (16, Full) /\
      field_offset ce save_file._magic (co_members sg) = OK (0, Full) /\ field_offset ce save_file._chksum (co_members sg) = OK (2, Full)).
  { intros ce H; unfold r70_check_cenv in H.
    destruct (ce ! save_file._SaveBuffer) as [sb|] eqn:Esb; [| discriminate].
    destruct (ce ! save_file._SaveFile) as [sf|] eqn:Esf; [| discriminate].
    destruct (ce ! save_file._MainMenuSaveData) as [mm|] eqn:Emm; [| discriminate].
    destruct (ce ! save_file._SaveBlockSignature) as [sg|] eqn:Esg; [| discriminate].
    destruct (co_su sb) eqn:U1; [| discriminate]; destruct (co_su sf) eqn:U2; [| discriminate];
    destruct (co_su mm) eqn:U3; [| discriminate]; destruct (co_su sg) eqn:U4; [| discriminate].
    apply andb_prop in H as [H F12]; apply andb_prop in H as [H F11]; apply andb_prop in H as [H F10]; apply andb_prop in H as [H F9].
    apply andb_prop in H as [H F8];  apply andb_prop in H as [H F7];  apply andb_prop in H as [H F6];  apply andb_prop in H as [H F5].
    apply andb_prop in H as [H F4];  apply andb_prop in H as [H F3];  apply andb_prop in H as [H F2];  apply andb_prop in H as [H F1].
    apply andb_prop in H as [H S4];  apply andb_prop in H as [H S3];  apply andb_prop in H as [H S2];  apply andb_prop in H as [H S1].
    apply andb_prop in H as [H C4];  apply andb_prop in H as [H C3];  apply andb_prop in H as [C1 C2].
    apply Z.eqb_eq in S1; apply Z.eqb_eq in S2; apply Z.eqb_eq in S3; apply Z.eqb_eq in S4.
    apply r70_fo_eq_ok in F1; apply r70_fo_eq_ok in F2; apply r70_fo_eq_ok in F3; apply r70_fo_eq_ok in F4.
    apply r70_fo_eq_ok in F5; apply r70_fo_eq_ok in F6; apply r70_fo_eq_ok in F7; apply r70_fo_eq_ok in F8.
    apply r70_fo_eq_ok in F9; apply r70_fo_eq_ok in F10; apply r70_fo_eq_ok in F11; apply r70_fo_eq_ok in F12.
    exists sb, sf, mm, sg; repeat split; assumption. }
  destruct (Hok _ r70_cenv_ok) as (sb & sf & mm & sg & Esb & Esf & Emm & Esg & U1 & U2 & U3 & U4 &
    C1 & C2 & C3 & C4 & S1 & S2 & S3 & S4 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Esb) as Hsb. pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Esf) as Hsf.
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Emm) as Hmm. pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Esg) as Hsg.
  exists sb, sf, mm, sg; repeat split; try assumption; try (cbn [sizeof]; rewrite ?Hsb, ?Hsf, ?Hmm, ?Hsg; assumption);
    first [ rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C1) | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C2)
          | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C3) | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C4) ]; assumption.
Qed.

Lemma jrb_full70_resolves_save_fn :
  forall lp fid fn, jrb_linked_full_70 lp ->
    (prog_defmap save_file.prog) ! fid = Some (Gfun (Internal fn)) ->
    exists b, Genv.find_symbol (globalenv lp) fid = Some b /\
              Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn).
Proof.
  intros lp fid fn H70 Hdm. destruct (jrb_full70_LO_save_file lp H70) as [Hlo _].
  destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlg).
  pose proof (proj1 (Genv.find_def_symbol (program_of_program lp) fid gd') Hgd') as (b & Hs & Hf).
  inv Hlg; lazymatch goal with Hlf : linkorder (Internal _) _ |- _ => inv Hlf end.
  exists b; split; [exact Hs | apply Genv.find_funct_ptr_iff; exact Hf].
Qed.

Local Lemma lms_no_save_exts :
  (prog_defmap level_main_scripts.prog) ! save_file._bzero = None /\
  (prog_defmap level_main_scripts.prog) ! save_file._bcopy = None /\
  (prog_defmap level_main_scripts.prog) ! save_file._osEepromLongWrite = None.
Proof. repeat split; vm_cast_no_check (eq_refl (@None (globdef Clight.fundef type))). Qed.

Lemma jrb_full70_resolves_save_ext3 :
  forall lp, jrb_linked_full_70 lp ->
    (exists b, Genv.find_symbol (globalenv lp) save_file._bzero = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "bzero"%string sg_bzero_hw) [tptr tvoid; tuint] tvoid cc_default)) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._bcopy = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "bcopy"%string sg_bcopy_hw) [tptr tvoid; tptr tvoid; tuint] tvoid cc_default)) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._osEepromLongWrite = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "osEepromLongWrite"%string sg_eeprom_sf)
                 [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default)).
Proof.
  intros lp H70. pose proof (jrb_full70_LO_save_file lp H70) as [Hlo _].
  unfold jrb_linked_full_70 in H70; rewrite app_assoc in H70.
  destruct (link_chain_app (jrb_core_rest ++ jrb_full_ng37) [level_main_scripts.prog] mario.prog lp H70) as (lp69 & H69 & Hrest).
  cbn in Hrest; destruct (link lp69 level_main_scripts.prog) as [lp'|] eqn:Hlk; [inv Hrest | discriminate].
  pose proof (jrb_full69_resolves_save_externals lp69 H69) as (Hz & Hc & _ & Hw).
  assert (Hstep : forall fid ef ta tr cc,
    (prog_defmap save_file.prog) ! fid = Some (Gfun (External ef ta tr cc)) ->
    (exists b, Genv.find_symbol (globalenv lp69) fid = Some b /\ Genv.find_funct_ptr (globalenv lp69) b = Some (External ef ta tr cc)) ->
    (prog_defmap level_main_scripts.prog) ! fid = None ->
    exists b, Genv.find_symbol (globalenv lp) fid = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (External ef ta tr cc)).
  { intros fid ef ta tr cc Hdm (b69 & Hs69 & Hf69) Hnone.
    destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlg).
    pose proof (proj1 (Genv.find_def_symbol (program_of_program lp) fid gd') Hgd') as (b & Hs & Hf).
    inv Hlg; lazymatch goal with Hlf : linkorder (External _ _ _ _) _ |- _ => inv Hlf end;
      [exists b; split; [exact Hs | apply Genv.find_funct_ptr_iff; exact Hf] |].
    exfalso. lazymatch goal with Hdi : (prog_defmap _) ! fid = Some (Gfun (Internal ?f2)) |- _ =>
      destruct (link_program_internal_origin lp69 level_main_scripts.prog lp fid f2 Hlk Hdi) as [H1 | H2] end.
    - pose proof (proj1 (Genv.find_def_symbol (program_of_program lp69) fid _) H1) as (b1 & Hs1 & Hf1).
      change (Genv.find_symbol (globalenv lp69) fid = Some b1) in Hs1; rewrite Hs69 in Hs1; inv Hs1.
      match type of Hf1 with _ = Some (Gfun (Internal ?fi)) =>
        assert (Hf' : Genv.find_funct_ptr (globalenv lp69) b1 = Some (Internal fi)) by (apply Genv.find_funct_ptr_iff; exact Hf1) end;
      rewrite Hf69 in Hf'; discriminate.
    - rewrite Hnone in H2; discriminate. }
  destruct lms_no_save_exts as (Nz & Nc & Nw).
  repeat split; (eapply Hstep; [vm_compute; reflexivity | eassumption | assumption]).
Qed.

Lemma jrb_full70_find_save_globals :
  forall lp, jrb_linked_full_70 lp ->
    (exists b, Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._gSaveFileModified = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._gSIEventMesgQueue = Some b).
Proof.
  intros lp H70. destruct (jrb_full70_LO_save_file lp H70) as [Hlo _].
  assert (Hsy : forall id gv, (prog_defmap save_file.prog) ! id = Some (Gvar gv) ->
                  exists b, Genv.find_symbol (globalenv lp) id = Some b).
  { intros id gv Hdm. destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & _).
    destruct (proj1 (Genv.find_def_symbol (program_of_program lp) id gd') Hgd') as (b & Hs & _). exists b; exact Hs. }
  repeat split; (eapply Hsy; [vm_compute; reflexivity]).
Qed.

(* 2. Unified Save-File Frame Invariant `sf70_inv` & Byte-Level Preservation *)
Record sf70_inv (b_save b_sfm b_mmm : block) (m0 m : mem) (ep : Z -> byte) : Prop := {
  sfi_ple   : Ple (Mem.nextblock m0) (Mem.nextblock m);
  sfi_u     : Mem.unchanged_on (fun b o => (b = b_save /\ (o < 0 \/ 512 <= o)) \/ (b <> b_save /\ b <> b_sfm /\ b <> b_mmm)) m0 m;
  sfi_st    : spec_all4_jrb_star3_bit0 b_save m;
  sfi_ep    : spec_eeprom_jrb_star3_bit0 ep;
  sfi_noblk : forall b0, spec_mem_no_blk b0 m0 -> spec_mem_no_blk b0 m
}.

Lemma sf70_inv_refl :
  forall b_save b_sfm b_mmm m ep,
    spec_all4_jrb_star3_bit0 b_save m -> spec_eeprom_jrb_star3_bit0 ep ->
    sf70_inv b_save b_sfm b_mmm m m ep.
Proof. intros. constructor; [apply Ple_refl | apply Mem.unchanged_on_refl | assumption | assumption | auto]. Qed.

Lemma sf70_inv_trans :
  forall b_save b_sfm b_mmm m0 m1 m2 ep1 ep2,
    sf70_inv b_save b_sfm b_mmm m0 m1 ep1 -> sf70_inv b_save b_sfm b_mmm m1 m2 ep2 ->
    sf70_inv b_save b_sfm b_mmm m0 m2 ep2.
Proof.
  intros b_save b_sfm b_mmm m0 m1 m2 ep1 ep2 H1 H2. constructor.
  - exact (Ple_trans _ _ _ (sfi_ple _ _ _ _ _ _ H1) (sfi_ple _ _ _ _ _ _ H2)).
  - exact (Mem.unchanged_on_trans _ _ _ _ (sfi_u _ _ _ _ _ _ H1) (sfi_u _ _ _ _ _ _ H2)).
  - exact (sfi_st _ _ _ _ _ _ H2). - exact (sfi_ep _ _ _ _ _ _ H2).
  - intros b0 Hnb. exact (sfi_noblk _ _ _ _ _ _ H2 b0 (sfi_noblk _ _ _ _ _ _ H1 b0 Hnb)).
Qed.

Lemma encode_val_non_ptr_no_frag_ptr :
  forall ch v mv, (match v with Vptr _ _ => False | _ => True end) ->
    In mv (encode_val ch v) -> match mv with Fragment (Vptr _ _) _ _ => False | _ => True end.
Proof.
  intros ch v mv Hnv Hin; destruct v; try contradiction; unfold encode_val in Hin; destruct ch; cbn in Hin;
    repeat match goal with
    | H : In _ (inj_bytes _) |- _ => apply in_map_iff in H as (? & <- & _); exact I
    | H : In _ (inj_value _ _) |- _ => apply in_map_iff in H as (? & <- & _); exact I
    | H : In _ (repeat Undef _) |- _ => apply repeat_spec in H; subst; exact I
    end; intuition (subst; exact I).
Qed.

Lemma loadbytes_1_extract :
  forall m b ofs n bs k,
    Mem.loadbytes m b ofs n = Some bs -> (k < List.length bs)%nat ->
    Mem.loadbytes m b (ofs + Z.of_nat k) 1 = Some [nth k bs Undef].
Proof.
  intros m b ofs n bs k Hlb Hk. pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
  assert (Hsp1 : Mem.loadbytes m b ofs (Z.of_nat k + (n - Z.of_nat k)) = Some bs)
    by (replace (Z.of_nat k + (n - Z.of_nat k)) with n by lia; exact Hlb).
  destruct (Mem.loadbytes_split _ _ _ (Z.of_nat k) (n - Z.of_nat k) _ Hsp1 ltac:(lia) ltac:(lia)) as (a & c & Ha & Hc & Eac).
  assert (Hsp2 : Mem.loadbytes m b (ofs + Z.of_nat k) (1 + (n - Z.of_nat k - 1)) = Some c)
    by (replace (1 + (n - Z.of_nat k - 1)) with (n - Z.of_nat k) by lia; exact Hc).
  destruct (Mem.loadbytes_split _ _ _ 1 (n - Z.of_nat k - 1) _ Hsp2 ltac:(lia) ltac:(lia)) as (x & y & Hx & _ & Eyc).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Ha) as La; pose proof (Mem.loadbytes_length _ _ _ _ _ Hx) as Lx.
  destruct x as [| m0 [|]]; cbn in Lx; try lia.
  replace (nth k bs Undef) with m0; [exact Hx |].
  rewrite Eac, Eyc, app_nth2 by lia; replace (k - List.length a)%nat with 0%nat by lia; reflexivity.
Qed.

Lemma mem_store_non_ptr_preserves_noblk :
  forall ch m b ofs v m' b0,
    (match v with Vptr _ _ => False | _ => True end) ->
    Mem.store ch m b ofs v = Some m' -> spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m'.
Proof.
  intros ch m b ofs v m' b0 Hnv Hst Hnb b1 ofs1 n bs mv Hlb Hin.
  destruct (In_nth bs mv Undef Hin) as (k & Hk & <-).
  pose proof (loadbytes_1_extract _ _ _ _ _ _ Hlb Hk) as Hlb_k. set (o := ofs1 + Z.of_nat k) in *.
  destruct (classic (b1 = b /\ ofs <= o < ofs + size_chunk ch)) as [[-> Hin_r] | Hout].
  - pose proof (Mem.loadbytes_store_same _ _ _ _ _ _ Hst) as Hsm.
    assert (Hk' : (Z.to_nat (o - ofs) < List.length (encode_val ch v))%nat) by (rewrite encode_val_length; destruct ch; cbn in *; lia).
    pose proof (loadbytes_1_extract _ _ _ _ _ _ Hsm Hk') as Hsub.
    replace (ofs + Z.of_nat (Z.to_nat (o - ofs))) with o in Hsub by lia. rewrite Hsub in Hlb_k; inv Hlb_k.
    pose proof (encode_val_non_ptr_no_frag_ptr ch v _ Hnv (nth_In _ Undef Hk')) as Hno.
    destruct (nth (Z.to_nat (o - ofs)) (encode_val ch v) Undef) as [| | v0 ? ?]; try exact I; destruct v0; try exact I; contradiction.
  - rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst b1 o 1) in Hlb_k; [| destruct (peq b1 b) as [-> | ?]; [right; lia | left; auto]].
    exact (Hnb b1 o 1 [nth k bs Undef] (nth k bs Undef) Hlb_k (or_introl eq_refl)).
Qed.

Lemma sf70_store_int_step :
  forall b_save b_sfm b_mmm m0 m m' ep ch b ofs v,
    b_sfm <> b_save -> b_mmm <> b_save ->
    (match v with Vptr _ _ => False | _ => True end) ->
    ((b = b_save /\ 0 <= ofs /\ ofs + size_chunk ch <= 512 /\
      (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 ->
         eep_jrb_star3_ofs fi cp < ofs \/ ofs + size_chunk ch <= eep_jrb_star3_ofs fi cp)) \/
     b = b_sfm \/ b = b_mmm) ->
    Mem.store ch m b ofs v = Some m' ->
    sf70_inv b_save b_sfm b_mmm m0 m ep -> sf70_inv b_save b_sfm b_mmm m0 m' ep.
Proof.
  intros b_save b_sfm b_mmm m0 m m' ep ch b ofs v Hsfm Hmmm Hnv Hloc Hst [Hple Hu Hst3 Hep Hnb].
  assert (Hnb_eq : Mem.nextblock m' = Mem.nextblock m) by (exact (Mem.nextblock_store _ _ _ _ _ _ Hst)).
  constructor.
  - rewrite Hnb_eq; exact Hple.
  - eapply Mem.unchanged_on_trans; [exact Hu | eapply Mem.store_unchanged_on; [exact Hst |]].
    intros o Ho Hp. destruct Hloc as [(-> & Hlo & Hhi & _) | [-> | ->]];
      destruct Hp as [[E [Hlt | Hge]] | (H1 & H2 & H3)]; try lia; try contradiction.
  - intros fi cp Hfi Hcp; destruct (Hst3 fi cp Hfi Hcp) as (sb & Hld & Hz); exists sb; split; [| exact Hz].
    erewrite Mem.load_store_other; [exact Hld | exact Hst |].
    destruct Hloc as [(-> & _ & _ & Hd) | [-> | ->]];
      [right; cbn [size_chunk]; specialize (Hd fi cp Hfi Hcp); unfold eep_jrb_star3_ofs in Hd; lia | left; exact (not_eq_sym Hsfm) | left; exact (not_eq_sym Hmmm)].
  - exact Hep.
  - intros b0 H0. exact (mem_store_non_ptr_preserves_noblk _ _ _ _ _ _ _ Hnv Hst (Hnb b0 H0)).
Qed.

(* 3. Pure Helpers on `jrb_linked_full_70`: calc_checksum, get_coin_score_age,
      add_save_block_signature, set/touch_coin_score_age, touch_high_score_ages *)
Lemma sf70_exec_readonly_stmt :
  forall ge e s,
    (fix ro (s0 : statement) : bool :=
       match s0 with
       | Sskip | Sbreak | Scontinue | Sreturn _ | Sset _ _ => true
       | Ssequence a b | Sifthenelse _ a b | Sloop a b => ro a && ro b
       | _ => false end) s = true ->
    forall le m t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> t = E0 /\ m' = m.
Proof.
  intros ge e s Hro le m t le' m' out Hex.
  induction Hex; cbn in Hro; try discriminate; try (split; reflexivity);
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    repeat match goal with IH : ?x = true -> _ |- _ =>
      let H := fresh in assert (H : x = true) by (try assumption; apply andb_true_intro; split; assumption);
      specialize (IH H) as [? ?]; subst; clear H end;
    try (split; reflexivity); try (destruct b; eauto).
Qed.

Lemma sem_cast_int_no_ptr :
  forall v ty vr m, sem_cast v ty tushort m = Some vr -> match vr with Vptr _ _ => False | _ => True end.
Proof.
  intros v ty vr m H; unfold sem_cast in H.
  destruct ty; cbn [classify_cast] in H; try discriminate;
    try (destruct i); try (destruct s); try (destruct f); cbn [classify_cast intsize_eq] in H;
    destruct v; cbn in H; try discriminate;
    repeat match type of H with
      | context [intsize_eq ?a ?b] => destruct (intsize_eq a b); cbn in H
      | context [Archi.ptr64] => change Archi.ptr64 with false in H; cbn in H
      | context [match ?x with Some _ => _ | None => _ end] => destruct x; try discriminate end;
    inv H; exact I.
Qed.

Lemma sf70_assign_int_step :
  forall ge m m0 m' ep b_save b_sfm b_mmm ty chunk b ofs v,
    b_sfm <> b_save -> b_mmm <> b_save ->
    access_mode ty = By_value chunk ->
    assign_loc ge ty m b ofs Full v m' ->
    (match v with Vptr _ _ => False | _ => True end) ->
    ((b = b_save /\ 0 <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk chunk <= 512 /\
      (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 ->
         eep_jrb_star3_ofs fi cp < Ptrofs.unsigned ofs \/ Ptrofs.unsigned ofs + size_chunk chunk <= eep_jrb_star3_ofs fi cp)) \/
     b = b_sfm \/ b = b_mmm) ->
    sf70_inv b_save b_sfm b_mmm m0 m ep ->
    sf70_inv b_save b_sfm b_mmm m0 m' ep.
Proof.
  intros ge m m0 m' ep b_save b_sfm b_mmm ty chunk b ofs v Hsfm Hmmm Ham Hal Hnv Hloc Hinv.
  inv Hal; [rewrite Ham in H; inv H; cbn [Mem.storev] in *; eapply sf70_store_int_step; eassumption
           | rewrite Ham in H; discriminate].
Qed.

Local Fixpoint chk_ok (s0 : statement) : bool :=
  match s0 with
  | Sset i e0 => if Pos.eqb i save_file._chksum then match e0 with Ecast _ ty => if type_eq ty tushort then true else false | _ => false end else true
  | Sreturn (Some (Etempvar i _)) => Pos.eqb i save_file._chksum
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => chk_ok a && chk_ok b
  | Sskip | Sbreak | Scontinue => true | _ => false end.

Local Lemma chk_ok_exec : forall ge e s la mx t1 lb my out1,
  exec_stmt function_entry2 ge e la mx s t1 lb my out1 -> chk_ok s = true ->
  (match la ! save_file._chksum with Some (Vptr _ _) => False | _ => True end) ->
  (match lb ! save_file._chksum with Some (Vptr _ _) => False | _ => True end) /\
  (match out1 with Out_return (Some (Vptr _ _, _)) => False | Out_return None => False | _ => True end).
Proof.
  intros ge e s la mx t1 lb my out1 Hex; induction Hex; intros Hok Hc; cbn in Hok; try discriminate; try (split; [exact Hc | exact I]).
  - destruct (Pos.eqb id save_file._chksum) eqn:Ei.
    + apply Pos.eqb_eq in Ei; subst id. destruct a; try discriminate. destruct (type_eq _ tushort) as [-> | ?]; [| discriminate].
      inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        split; [rewrite PTree.gss; eapply sem_cast_int_no_ptr; eassumption | exact I].
    + apply Pos.eqb_neq in Ei; split; [rewrite PTree.gso by exact (not_eq_sym Ei); exact Hc | exact I].
  - apply andb_prop in Hok as [H1 H2]; destruct (IHHex1 H1 Hc) as [Hc1 _]; exact (IHHex2 H2 Hc1).
  - apply andb_prop in Hok as [H1 _]; exact (IHHex H1 Hc).
  - apply andb_prop in Hok as [H1 H2]; destruct b; [exact (IHHex H1 Hc) | exact (IHHex H2 Hc)].
  - lazymatch goal with He : eval_expr _ _ _ _ ?ex _ |- _ => destruct ex; try discriminate;
      change (Pos.eqb i save_file._chksum = true) in Hok; apply Pos.eqb_eq in Hok; subst i; split; [exact Hc |];
      inv He; [match goal with E : _ ! save_file._chksum = Some _ |- _ => rewrite E in Hc end; destruct v; exact Hc | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  - apply andb_prop in Hok as [H1 _]; destruct (IHHex H1 Hc) as [Hc1 Ho1]; split; [exact Hc1 | inv H; [exact I | exact Ho1]].
  - apply andb_prop in Hok as [H1 H2]; destruct (IHHex1 H1 Hc) as [Hc1 _]; destruct (IHHex2 H2 Hc1) as [Hc2 Ho2];
      split; [exact Hc2 | inv H0; [exact I | exact Ho2]].
  - apply andb_prop in Hok as [H1 H2]; destruct (IHHex1 H1 Hc) as [Hc1 _]; destruct (IHHex2 H2 Hc1) as [Hc2 _];
      exact (IHHex3 (andb_true_intro (conj H1 H2)) Hc2).
Qed.

Lemma op_full70_calc_checksum :
  forall lp m vargs t m' vres, jrb_linked_full_70 lp ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_calc_checksum) vargs t m' vres ->
    t = E0 /\ m' = m /\ (match vres with Vptr _ _ => False | _ => True end).
Proof.
  intros lp m vargs t m' vres _ Hfc.
  inv Hfc; lazymatch goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  cbn [fn_vars fn_return save_file.f_calc_checksum] in *.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end.
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn in Hfr; inv Hfr end.
  destruct (sf70_exec_readonly_stmt _ _ (fn_body save_file.f_calc_checksum) ltac:(vm_compute; reflexivity) _ _ _ _ _ _ ltac:(eassumption)) as [-> ->].
  split; [reflexivity | split; [reflexivity |]].
  destruct (chk_ok_exec _ _ (fn_body save_file.f_calc_checksum) _ _ _ _ _ _ ltac:(eassumption) ltac:(vm_compute; reflexivity)
                 ltac:(cbn [fn_params fn_temps save_file.f_calc_checksum bind_parameter_temps create_undef_temps] in *;
                       destruct vargs as [| v1 [| v2 [|]]]; try discriminate; inv H7; cbn; exact I))
    as [_ Ho].
  unfold outcome_result_value in *.
  destruct out as [| | | [[vr tr]|]]; try contradiction;
    destruct H2 as [_ H2]; exact (sem_cast_int_no_ptr _ _ _ _ H2).
Qed.

Lemma op_full70_get_coin_score_age :
  forall lp m vargs t m' vres, jrb_linked_full_70 lp ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_get_coin_score_age) vargs t m' vres ->
    t = E0 /\ m' = m.
Proof.
  intros lp m vargs t m' vres _ Hfc.
  inv Hfc; lazymatch goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  cbn [fn_vars save_file.f_get_coin_score_age] in *.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end.
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn in Hfr; inv Hfr end.
  exact (sf70_exec_readonly_stmt _ _ (fn_body save_file.f_get_coin_score_age) ltac:(vm_compute; reflexivity) _ _ _ _ _ _ ltac:(eassumption)).
Qed.
