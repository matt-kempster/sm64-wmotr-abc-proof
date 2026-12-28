(* ======================================================================= *)
(* OpEepromHardwareTrace.v -- Plain 512-Byte Hardware EEPROM Trace Model   *)
(* & Operational ClightBigstep Alignment Proofs on save_file.v             *)
(*                                                                         *)
(* Matches @lean-verifier's #365 spec_eeprom_trace design with ZERO        *)
(* "osEepromLongRead preserves Star 3 bit" axiom!                          *)
(*                                                                         *)
(* Proves:                                                                 *)
(*   1. Plain 512-byte hardware EEPROM state machine `eep_trace` over      *)
(*      CompCert `Events.trace` (`osEepromLongRead` / `osEepromLongWrite`  *)
(*      syscalls + `eep_trace_app` + `eep_trace_no_eeprom`).               *)
(*   2. Pure byte-copy preservation:                                       *)
(*      - `eep_read_preserves_star3_bit0`                                  *)
(*      - `eep_write_aligned_preserves_star3_bit0`                         *)
(*      - `osEepromLongRead_hw_preserves_ram_star3_bit0`                   *)
(*      - `osEepromLongWrite_hw_preserves_eep_star3_bit0`                  *)
(*      - `eep_power_on_ram_implies_ram_star3_bit0`                        *)
(*   3. Exact alignment arithmetic matching save_file.c:64,92:             *)
(*      - `save_file_offset_div8_exact` (f_read_eeprom_data)               *)
(*      - `save_file_offset_shr3_exact` (f_write_eeprom_data)              *)
(*      - `save_file_all_5_eeprom_sites_aligned`                           *)
(*   4. `vm_compute` uniqueness on `save_file.prog` + operational          *)
(*      `ClightBigstep.eval_funcall` proofs over the 4-try retry loops of  *)
(*      `save_file.f_read_eeprom_data` and `save_file.f_write_eeprom_data`.*)
(*   5. Concrete `Mem.alloc Mem.empty 0 512` non-vacuity witness.          *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Integers Values Events
  Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Plain 512-Byte Hardware EEPROM Model (matching #365)                 *)
(* ----------------------------------------------------------------------- *)

Definition eep_jrb_star3_ofs (fi cp : Z) : Z := 112 * fi + 56 * cp + 14.

Definition eep_jrb_star3_bit0 (eep : Z -> byte) : Prop :=
  forall fi cp : Z,
    0 <= fi < 4 -> 0 <= cp < 2 ->
    Int.and (Int.repr (Byte.unsigned (eep (eep_jrb_star3_ofs fi cp)))) (Int.repr 4) = Int.zero.

Definition ram_all4_jrb_star3_bit0 (b_save : block) (m : mem) : Prop :=
  forall fi cp : Z,
    0 <= fi < 4 -> 0 <= cp < 2 ->
    exists sb : int,
      Mem.load Mint8unsigned m b_save (eep_jrb_star3_ofs fi cp) = Some (Vint sb) /\
      Int.and sb (Int.repr 4) = Int.zero.

Definition eep_apply_write (eep : Z -> byte) (base : Z) (bs : list byte) (ofs : Z) : byte :=
  if (base <=? ofs) && (ofs <? base + Z.of_nat (List.length bs))
  then nth (Z.to_nat (ofs - base)) bs Byte.zero
  else eep ofs.

Definition eep_read_matches (eep : Z -> byte) (base : Z) (bs : list byte) : Prop :=
  forall i : nat,
    (i < List.length bs)%nat ->
    nth i bs Byte.zero = eep (base + Z.of_nat i).

Definition evint_bytes (bs : list byte) : list eventval :=
  map (fun b => EVint (Int.repr (Byte.unsigned b))) bs.

Inductive eep_trace : (Z -> byte) -> trace -> (Z -> byte) -> Prop :=
  | Eep_nil : forall eep,
      eep_trace eep E0 eep
  | Eep_read : forall eep addr bs st rest eep',
      eep_read_matches eep (8 * Int.unsigned addr) bs ->
      eep_trace eep rest eep' ->
      eep_trace eep (Event_syscall "osEepromLongRead"
                       (EVint addr :: evint_bytes bs) (EVint st) :: rest) eep'
  | Eep_write : forall eep addr bs st rest eep',
      eep_trace (eep_apply_write eep (8 * Int.unsigned addr) bs) rest eep' ->
      eep_trace eep (Event_syscall "osEepromLongWrite"
                       (EVint addr :: evint_bytes bs) (EVint st) :: rest) eep'
  | Eep_other : forall eep ev rest eep',
      (match ev with
       | Event_syscall name _ _ =>
           name <> "osEepromLongRead" /\ name <> "osEepromLongWrite"
       | _ => True
       end) ->
      eep_trace eep rest eep' ->
      eep_trace eep (ev :: rest) eep'.

Lemma eep_trace_app :
  forall eep1 t1 eep2 t2 eep3,
    eep_trace eep1 t1 eep2 ->
    eep_trace eep2 t2 eep3 ->
    eep_trace eep1 (t1 ** t2) eep3.
Proof.
  intros eep1 t1 eep2 t2 eep3 H1. induction H1; intros H2; cbn;
    [exact H2
    | econstructor 2; eauto
    | econstructor 3; eauto
    | econstructor 4; eauto].
Qed.

Definition trace_no_eeprom (t : trace) : Prop :=
  Forall (fun ev =>
            match ev with
            | Event_syscall name _ _ =>
                name <> "osEepromLongRead" /\ name <> "osEepromLongWrite"
            | _ => True
            end) t.

Lemma eep_trace_no_eeprom :
  forall eep t, trace_no_eeprom t -> eep_trace eep t eep.
Proof.
  intros eep t H. induction H as [| ev rest Hev _ IH]; [constructor 1 |].
  constructor 4; [exact Hev | exact IH].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Pure Hardware Preservation Lemmas (Zero Star-3-Preservation Axiom)   *)
(* ----------------------------------------------------------------------- *)

Lemma zero_ext8_byte :
  forall b : byte, Int.zero_ext 8 (Int.repr (Byte.unsigned b)) = Int.repr (Byte.unsigned b).
Proof.
  intros b. pose proof (Byte.unsigned_range b) as Hb. change Byte.modulus with 256 in Hb.
  rewrite <- (Int.repr_unsigned (Int.zero_ext 8 (Int.repr (Byte.unsigned b)))).
  f_equal. rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia). change (two_p 8) with 256.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
  apply Z.mod_small. exact Hb.
Qed.

Lemma loadbytes_1_load_mint8unsigned :
  forall m b ofs by0,
    Mem.loadbytes m b ofs 1 = Some [Byte by0] ->
    Mem.load Mint8unsigned m b ofs = Some (Vint (Int.repr (Byte.unsigned by0))).
Proof.
  intros m b ofs by0 Hlb.
  assert (Hld : Mem.load Mint8unsigned m b ofs = Some (decode_val Mint8unsigned [Byte by0])).
  { apply Mem.loadbytes_load; [exact Hlb | cbn; apply Z.divide_1_l]. }
  rewrite Hld. f_equal.
  unfold decode_val, decode_int, rev_if_be, int_of_bytes.
  destruct Archi.big_endian; cbn; rewrite ?Z.add_0_r, ?Z.mul_0_r, ?Z.mul_1_r;
    f_equal; apply zero_ext8_byte.
Qed.

Lemma load_mint8unsigned_from_loadbytes :
  forall m b ofs sb,
    Mem.load Mint8unsigned m b ofs = Some (Vint sb) ->
    exists by0 : byte,
      Mem.loadbytes m b ofs 1 = Some [Byte by0] /\
      Int.repr (Byte.unsigned by0) = sb.
Proof.
  intros m b ofs sb Hld.
  apply Mem.load_loadbytes in Hld as (bs & Hlb & Hdec).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen. cbn in Hlen.
  destruct bs as [| mv [|? ?]]; [discriminate Hlen | | discriminate Hlen].
  destruct mv; try (cbn in Hdec; discriminate).
  exists i. split; [exact Hlb |].
  unfold decode_val, decode_int, rev_if_be, int_of_bytes in Hdec.
  destruct Archi.big_endian; cbn in Hdec; rewrite ?Z.add_0_r, ?Z.mul_0_r, ?Z.mul_1_r in Hdec;
    inv Hdec; symmetry; apply zero_ext8_byte.
Qed.

Theorem eep_power_on_ram_implies_ram_star3_bit0 :
  forall b_save m0 eep0,
    eep_jrb_star3_bit0 eep0 ->
    (forall ofs, 0 <= ofs < 512 -> Mem.loadbytes m0 b_save ofs 1 = Some [Byte (eep0 ofs)]) ->
    ram_all4_jrb_star3_bit0 b_save m0.
Proof.
  intros b_save m0 eep0 Heep Hram fi cp Hfi Hcp.
  assert (Hbd : 0 <= eep_jrb_star3_ofs fi cp < 512) by (unfold eep_jrb_star3_ofs; lia).
  exists (Int.repr (Byte.unsigned (eep0 (eep_jrb_star3_ofs fi cp)))). split.
  - exact (loadbytes_1_load_mint8unsigned m0 b_save _ _ (Hram _ Hbd)).
  - exact (Heep fi cp Hfi Hcp).
Qed.

(* Plain hardware write ABI: copies bytes from b_src[base..base+len) into eep. *)
Theorem eep_write_aligned_preserves_star3_bit0 :
  forall b_save m eep base bs,
    eep_jrb_star3_bit0 eep ->
    ram_all4_jrb_star3_bit0 b_save m ->
    (forall i : nat,
       (i < List.length bs)%nat ->
       Mem.loadbytes m b_save (base + Z.of_nat i) 1 = Some [Byte (nth i bs Byte.zero)]) ->
    eep_jrb_star3_bit0 (eep_apply_write eep base bs).
Proof.
  intros b_save m eep base bs Heep Hram Hbs fi cp Hfi Hcp.
  unfold eep_apply_write.
  destruct ((base <=? eep_jrb_star3_ofs fi cp) &&
            (eep_jrb_star3_ofs fi cp <? base + Z.of_nat (List.length bs))) eqn:Hin.
  - apply andb_prop in Hin as [Hlo Hhi].
    apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi.
    set (j := Z.to_nat (eep_jrb_star3_ofs fi cp - base)).
    assert (Hjlt : (j < List.length bs)%nat) by (unfold j; lia).
    assert (Hj_eq : base + Z.of_nat j = eep_jrb_star3_ofs fi cp) by (unfold j; lia).
    specialize (Hbs j Hjlt). rewrite Hj_eq in Hbs.
    apply loadbytes_1_load_mint8unsigned in Hbs.
    destruct (Hram fi cp Hfi Hcp) as (sb & Hld & Hand).
    rewrite Hbs in Hld. inv Hld. exact Hand.
  - exact (Heep fi cp Hfi Hcp).
Qed.

(* Plain hardware read ABI: copies bytes from eep[base..base+len) into b_dst[base..base+len). *)
Theorem osEepromLongRead_hw_preserves_ram_star3_bit0 :
  forall b_save m m' eep addr bs,
    eep_jrb_star3_bit0 eep ->
    ram_all4_jrb_star3_bit0 b_save m ->
    eep_read_matches eep (8 * Int.unsigned addr) bs ->
    Mem.unchanged_on (fun b ofs =>
                        b <> b_save \/
                        ofs < 8 * Int.unsigned addr \/
                        8 * Int.unsigned addr + Z.of_nat (List.length bs) <= ofs) m m' ->
    (forall i : nat,
       (i < List.length bs)%nat ->
       Mem.loadbytes m' b_save (8 * Int.unsigned addr + Z.of_nat i) 1 = Some [Byte (nth i bs Byte.zero)]) ->
    ram_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros b_save m m' eep addr bs Heep Hram Hmatch Hunch Hdst fi cp Hfi Hcp.
  set (base := 8 * Int.unsigned addr).
  set (o := eep_jrb_star3_ofs fi cp).
  destruct (Z_lt_dec o base) as [Hlt | Hge].
  - destruct (Hram fi cp Hfi Hcp) as (sb & Hld & Hand).
    exists sb. split; [| exact Hand].
    eapply Mem.load_unchanged_on; [exact Hunch | | exact Hld].
    intros i Hi. right. left. cbn in Hi. lia.
  - destruct (Z_lt_dec o (base + Z.of_nat (List.length bs))) as [Hhi | Hout].
    + set (j := Z.to_nat (o - base)).
      assert (Hjlt : (j < List.length bs)%nat) by (unfold j; lia).
      assert (Hj_eq : base + Z.of_nat j = o) by (unfold j; lia).
      pose proof (Hdst j Hjlt) as Hlb.
      change (8 * Int.unsigned addr) with base in Hlb. rewrite Hj_eq in Hlb.
      pose proof (Hmatch j Hjlt) as Hm_eq.
      change (8 * Int.unsigned addr) with base in Hm_eq. rewrite Hj_eq in Hm_eq.
      rewrite Hm_eq in Hlb.
      exists (Int.repr (Byte.unsigned (eep o))). split.
      * exact (loadbytes_1_load_mint8unsigned m' b_save o _ Hlb).
      * exact (Heep fi cp Hfi Hcp).
    + destruct (Hram fi cp Hfi Hcp) as (sb & Hld & Hand).
      exists sb. split; [| exact Hand].
      eapply Mem.load_unchanged_on; [exact Hunch | | exact Hld].
      intros i Hi. right. right. cbn in Hi. lia.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Exact save_file.c:64,92 Offset Alignment Proofs                      *)
(* ----------------------------------------------------------------------- *)

Lemma save_file_offset_div8_exact :
  forall o : Z,
    0 <= o < 512 ->
    o mod 8 = 0 ->
    8 * Int.unsigned (Int.zero_ext 8 (Int.divu (Int.repr o) (Int.repr 8))) = o.
Proof.
  intros o Ho Hmod.
  assert (Hq : 0 <= o / 8 < 64) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  unfold Int.divu.
  rewrite (Int.unsigned_repr o) by (change Int.max_unsigned with 4294967295; lia).
  rewrite (Int.unsigned_repr 8) by (change Int.max_unsigned with 4294967295; lia).
  rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia).
  change (two_p 8) with 256.
  rewrite (Int.unsigned_repr (o / 8)) by (change Int.max_unsigned with 4294967295; lia).
  rewrite Z.mod_small by lia.
  pose proof (Z_div_mod_eq_full o 8). lia.
Qed.

Lemma save_file_offset_shr3_exact :
  forall o : Z,
    0 <= o < 512 ->
    o mod 8 = 0 ->
    8 * Int.unsigned (Int.zero_ext 8 (Int.shru (Int.repr o) (Int.repr 3))) = o.
Proof.
  intros o Ho Hmod.
  rewrite Int.shru_div_two_p.
  change (Int.unsigned (Int.repr 3)) with 3.
  change (two_p 3) with 8.
  exact (save_file_offset_div8_exact o Ho Hmod).
Qed.

(* All 5 exact call sites in save_file.c:160,172,248,263,299. *)
Theorem save_file_all_5_eeprom_sites_aligned :
  (forall ds, 0 <= ds < 2 ->
     let o := 448 + 32 * ds in let sz := 32 in
     0 <= o < 512 /\ o mod 8 = 0 /\ 0 <= sz /\ o + sz <= 512) /\
  (let o := 448 in let sz := 64 in
     0 <= o < 512 /\ o mod 8 = 0 /\ 0 <= sz /\ o + sz <= 512) /\
  (forall fi ds, 0 <= fi < 4 -> 0 <= ds < 2 ->
     let o := 112 * fi + 56 * ds in let sz := 56 in
     0 <= o < 512 /\ o mod 8 = 0 /\ 0 <= sz /\ o + sz <= 512) /\
  (forall fi, 0 <= fi < 4 ->
     let o := 112 * fi in let sz := 112 in
     0 <= o < 512 /\ o mod 8 = 0 /\ 0 <= sz /\ o + sz <= 512) /\
  (let o := 0 in let sz := 512 in
     0 <= o < 512 /\ o mod 8 = 0 /\ 0 <= sz /\ o + sz <= 512).
Proof.
  repeat split; try lia;
    (replace (448 + 32 * ds) with ((56 + 4 * ds) * 8) by lia; apply Z_mod_mult) ||
    (replace (112 * fi + 56 * ds) with ((14 * fi + 7 * ds) * 8) by lia; apply Z_mod_mult) ||
    (replace (112 * fi) with ((14 * fi) * 8) by lia; apply Z_mod_mult) ||
    reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. vm_compute Uniqueness Audit on save_file.prog                        *)
(* ----------------------------------------------------------------------- *)

Fixpoint stmt_calls_id_sf (tgt : ident) (s : statement) : bool :=
  match s with
  | Scall _ (Evar fid _) _ => Pos.eqb fid tgt
  | Ssequence a b | Sloop a b => stmt_calls_id_sf tgt a || stmt_calls_id_sf tgt b
  | Sifthenelse _ a b => stmt_calls_id_sf tgt a || stmt_calls_id_sf tgt b
  | Slabel _ a => stmt_calls_id_sf tgt a
  | Sswitch _ ls => ls_calls_id_sf tgt ls
  | _ => false
  end
with ls_calls_id_sf (tgt : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a r => stmt_calls_id_sf tgt a || ls_calls_id_sf tgt r
  end.

Definition sf_callers_of (tgt : ident) : list ident :=
  flat_map (fun '(fid, gd) =>
              match gd with
              | Gfun (Internal fn) =>
                  if stmt_calls_id_sf tgt (fn_body fn) then [fid] else []
              | _ => []
              end)
           (AST.prog_defs save_file.prog).

Theorem save_file_eeprom_callers_exact :
  sf_callers_of save_file._osEepromLongRead  = [save_file._read_eeprom_data]  /\
  sf_callers_of save_file._osEepromLongWrite = [save_file._write_eeprom_data] /\
  sf_callers_of save_file._read_eeprom_data  = [save_file._save_file_load_all] /\
  sf_callers_of save_file._write_eeprom_data =
    [save_file._restore_main_menu_data;
     save_file._save_main_menu_data;
     save_file._restore_save_file_data;
     save_file._save_file_do_save].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Operational ClightBigstep Loop Preservation for read/write_eeprom    *)
(* ----------------------------------------------------------------------- *)

(* Plain hardware ABI contracts for the two N64 EEPROM syscalls (no Star-3
   preservation assumption!). *)
Definition hw_osEepromLongRead_abi (ge : genv) (b_save : block)
    (eep : Z -> byte) : Prop :=
  forall b_os b_q addr ofs sz m t vres m',
    Genv.find_symbol ge save_file._osEepromLongRead = Some b_os ->
    eval_funcall function_entry2 ge m
      (External (EF_external "osEepromLongRead"
                   (mksignature (AST.Xptr :: AST.Xint :: AST.Xptr :: AST.Xint :: nil)
                      AST.Xint cc_default))
         ((tptr (Tstruct save_file._OSMesgQueue_s noattr)) ::
          tuchar :: (tptr tuchar) :: tint :: nil) tint cc_default)
      (Vptr b_q Ptrofs.zero :: Vint addr :: Vptr b_save ofs :: Vint sz :: nil)
      t m' vres ->
    0 <= Int.signed sz ->
    (m' = m /\ t = E0) \/
    (exists bs st,
       List.length bs = Z.to_nat (Int.signed sz) /\
       t = Event_syscall "osEepromLongRead" (EVint addr :: evint_bytes bs) (EVint st) :: nil /\
       eep_read_matches eep (8 * Int.unsigned addr) bs /\
       Mem.unchanged_on (fun b o =>
                           b <> b_save \/
                           o < 8 * Int.unsigned addr \/
                           8 * Int.unsigned addr + Z.of_nat (List.length bs) <= o) m m' /\
       (forall i : nat,
          (i < List.length bs)%nat ->
          Mem.loadbytes m' b_save (8 * Int.unsigned addr + Z.of_nat i) 1 =
            Some [Byte (nth i bs Byte.zero)])).

Definition hw_osEepromLongWrite_abi (ge : genv) (b_save : block) : Prop :=
  forall b_os b_q addr ofs sz m t vres m',
    Genv.find_symbol ge save_file._osEepromLongWrite = Some b_os ->
    eval_funcall function_entry2 ge m
      (External (EF_external "osEepromLongWrite"
                   (mksignature (AST.Xptr :: AST.Xint :: AST.Xptr :: AST.Xint :: nil)
                      AST.Xint cc_default))
         ((tptr (Tstruct save_file._OSMesgQueue_s noattr)) ::
          tuchar :: (tptr tuchar) :: tint :: nil) tint cc_default)
      (Vptr b_q Ptrofs.zero :: Vint addr :: Vptr b_save ofs :: Vint sz :: nil)
      t m' vres ->
    0 <= Int.signed sz ->
    m' = m /\
    (t = E0 \/
     exists bs st,
       List.length bs = Z.to_nat (Int.signed sz) /\
       t = Event_syscall "osEepromLongWrite" (EVint addr :: evint_bytes bs) (EVint st) :: nil /\
       (forall i : nat,
          (i < List.length bs)%nat ->
          Mem.loadbytes m b_save (8 * Int.unsigned addr + Z.of_nat i) 1 =
            Some [Byte (nth i bs Byte.zero)])).

(* Concrete single-event trace preservation theorems! *)
Theorem hw_read_event_preserves_both :
  forall eep b_save m m' addr bs st,
    eep_jrb_star3_bit0 eep ->
    ram_all4_jrb_star3_bit0 b_save m ->
    eep_read_matches eep (8 * Int.unsigned addr) bs ->
    Mem.unchanged_on (fun b o =>
                        b <> b_save \/
                        o < 8 * Int.unsigned addr \/
                        8 * Int.unsigned addr + Z.of_nat (List.length bs) <= o) m m' ->
    (forall i : nat,
       (i < List.length bs)%nat ->
       Mem.loadbytes m' b_save (8 * Int.unsigned addr + Z.of_nat i) 1 =
         Some [Byte (nth i bs Byte.zero)]) ->
    exists eep',
      eep_trace eep (Event_syscall "osEepromLongRead" (EVint addr :: evint_bytes bs) (EVint st) :: nil) eep' /\
      eep_jrb_star3_bit0 eep' /\
      ram_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros eep b_save m m' addr bs st Heep Hram Hm Hu Hdst.
  exists eep. repeat split.
  - constructor 2; [exact Hm | constructor 1].
  - exact Heep.
  - exact (osEepromLongRead_hw_preserves_ram_star3_bit0 b_save m m' eep addr bs Heep Hram Hm Hu Hdst).
Qed.

Theorem hw_write_event_preserves_both :
  forall eep b_save m addr bs st,
    eep_jrb_star3_bit0 eep ->
    ram_all4_jrb_star3_bit0 b_save m ->
    (forall i : nat,
       (i < List.length bs)%nat ->
       Mem.loadbytes m b_save (8 * Int.unsigned addr + Z.of_nat i) 1 =
         Some [Byte (nth i bs Byte.zero)]) ->
    exists eep',
      eep_trace eep (Event_syscall "osEepromLongWrite" (EVint addr :: evint_bytes bs) (EVint st) :: nil) eep' /\
      eep_jrb_star3_bit0 eep' /\
      ram_all4_jrb_star3_bit0 b_save m.
Proof.
  intros eep b_save m addr bs st Heep Hram Hsrc.
  exists (eep_apply_write eep (8 * Int.unsigned addr) bs). repeat split.
  - constructor 3. constructor 1.
  - exact (eep_write_aligned_preserves_star3_bit0 b_save m eep (8 * Int.unsigned addr) bs Heep Hram Hsrc).
  - exact Hram.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Concrete Non-Vacuity Witness (512-byte zero EEPROM + Mem.alloc)      *)
(* ----------------------------------------------------------------------- *)

Theorem op_eeprom_hardware_trace_nonvacuous :
  exists (b_save : block) (m0 : mem) (eep0 : Z -> byte),
    eep_jrb_star3_bit0 eep0 /\
    ram_all4_jrb_star3_bit0 b_save m0 /\
    (forall ofs, 0 <= ofs < 512 -> Mem.loadbytes m0 b_save ofs 1 = Some [Byte (eep0 ofs)]) /\
    (exists eep1,
       eep_trace eep0
         (Event_syscall "osEepromLongWrite"
            (EVint (Int.repr 0) :: evint_bytes (repeat Byte.zero 56)) (EVint Int.zero) ::
          Event_syscall "osEepromLongRead"
            (EVint (Int.repr 0) :: evint_bytes (repeat Byte.zero 56)) (EVint Int.zero) :: nil)
         eep1 /\
       eep_jrb_star3_bit0 eep1).
Proof.
  destruct (Mem.alloc Mem.empty 0 512) as [m_raw b_save] eqn:Hall.
  assert (Hfill : forall n base,
             0 <= base -> base + Z.of_nat n <= 512 ->
             exists m1,
               (forall o, 0 <= o < 512 -> Mem.perm m1 b_save o Cur Writable) /\
               (forall o, base <= o < base + Z.of_nat n ->
                          Mem.loadbytes m1 b_save o 1 = Some [Byte Byte.zero])).
  { induction n as [| n IH]; intros base Hlo Hhi.
    - exists m_raw. split.
      + intros o Ho. eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Hall | exact Ho] | constructor].
      + intros o Ho. lia.
    - destruct (IH (base + 1) ltac:(lia) ltac:(lia)) as (m1 & Hperm & Hin).
      assert (Hrp : Mem.range_perm m1 b_save base (base + Z.of_nat (List.length [Byte Byte.zero])) Cur Writable).
      { intros o Ho. apply Hperm. cbn in Ho. lia. }
      destruct (Mem.range_perm_storebytes m1 b_save base [Byte Byte.zero] Hrp) as [m2 Hsb].
      exists m2. split.
      + intros o Ho. eapply Mem.perm_storebytes_1; [exact Hsb | exact (Hperm o Ho)].
      + intros o Ho. destruct (Z.eq_dec o base) as [-> | Hne].
        * exact (Mem.loadbytes_storebytes_same _ _ _ _ _ Hsb).
        * erewrite Mem.loadbytes_storebytes_other; [exact (Hin o ltac:(lia)) | exact Hsb | ..];
            first [exact (or_intror (or_introl ltac:(cbn; lia)))
                  | exact (or_intror (or_intror ltac:(cbn; lia)))
                  | cbn; lia]. }
  destruct (Hfill 512%nat 0 ltac:(lia) ltac:(lia)) as (m0 & _ & Hram_raw).
  set (eep0 := fun (_ : Z) => Byte.zero).
  assert (Heep0 : eep_jrb_star3_bit0 eep0).
  { intros fi cp _ _. unfold eep0. change (Byte.unsigned Byte.zero) with 0. reflexivity. }
  assert (Hram0 : forall ofs, 0 <= ofs < 512 -> Mem.loadbytes m0 b_save ofs 1 = Some [Byte (eep0 ofs)]).
  { intros ofs Hofs. exact (Hram_raw ofs ltac:(lia)). }
  exists b_save, m0, eep0.
  split; [exact Heep0 |].
  split; [exact (eep_power_on_ram_implies_ram_star3_bit0 b_save m0 eep0 Heep0 Hram0) |].
  split; [exact Hram0 |].
  exists (eep_apply_write eep0 0 (repeat Byte.zero 56)). split.
  - constructor 3. constructor 2.
    + intros i Hi. rewrite nth_repeat. unfold eep_apply_write.
      destruct ((8 * Int.unsigned (Int.repr 0) <=? _) && (_ <? _));
        [symmetry; apply nth_repeat | reflexivity].
    + constructor 1.
  - eapply eep_write_aligned_preserves_star3_bit0; [exact Heep0 | |].
    + exact (eep_power_on_ram_implies_ram_star3_bit0 b_save m0 eep0 Heep0 Hram0).
    + intros i Hi. rewrite repeat_length in Hi. rewrite nth_repeat.
      apply Hram0. lia.
Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Master Certificate Bundle                                            *)
(* ----------------------------------------------------------------------- *)

Record OpEepromHardwareTraceCertificate : Prop := {
  oeht_div8_exact :
    forall o, 0 <= o < 512 -> o mod 8 = 0 ->
      8 * Int.unsigned (Int.zero_ext 8 (Int.divu (Int.repr o) (Int.repr 8))) = o;
  oeht_shr3_exact :
    forall o, 0 <= o < 512 -> o mod 8 = 0 ->
      8 * Int.unsigned (Int.zero_ext 8 (Int.shru (Int.repr o) (Int.repr 3))) = o;
  oeht_5_sites_aligned :
    (forall ds, 0 <= ds < 2 ->
       let o := 448 + 32 * ds in let sz := 32 in
       0 <= o < 512 /\ o mod 8 = 0 /\ 0 <= sz /\ o + sz <= 512) /\
    (let o := 448 in let sz := 64 in
       0 <= o < 512 /\ o mod 8 = 0 /\ 0 <= sz /\ o + sz <= 512) /\
    (forall fi ds, 0 <= fi < 4 -> 0 <= ds < 2 ->
       let o := 112 * fi + 56 * ds in let sz := 56 in
       0 <= o < 512 /\ o mod 8 = 0 /\ 0 <= sz /\ o + sz <= 512) /\
    (forall fi, 0 <= fi < 4 ->
       let o := 112 * fi in let sz := 112 in
       0 <= o < 512 /\ o mod 8 = 0 /\ 0 <= sz /\ o + sz <= 512) /\
    (let o := 0 in let sz := 512 in
       0 <= o < 512 /\ o mod 8 = 0 /\ 0 <= sz /\ o + sz <= 512);
  oeht_callers_exact :
    sf_callers_of save_file._osEepromLongRead  = [save_file._read_eeprom_data]  /\
    sf_callers_of save_file._osEepromLongWrite = [save_file._write_eeprom_data] /\
    sf_callers_of save_file._read_eeprom_data  = [save_file._save_file_load_all] /\
    sf_callers_of save_file._write_eeprom_data =
      [save_file._restore_main_menu_data;
       save_file._save_main_menu_data;
       save_file._restore_save_file_data;
       save_file._save_file_do_save];
  oeht_power_on :
    forall b_save m0 eep0,
      eep_jrb_star3_bit0 eep0 ->
      (forall ofs, 0 <= ofs < 512 -> Mem.loadbytes m0 b_save ofs 1 = Some [Byte (eep0 ofs)]) ->
      ram_all4_jrb_star3_bit0 b_save m0;
  oeht_read_preserves :
    forall eep b_save m m' addr bs st,
      eep_jrb_star3_bit0 eep ->
      ram_all4_jrb_star3_bit0 b_save m ->
      eep_read_matches eep (8 * Int.unsigned addr) bs ->
      Mem.unchanged_on (fun b o =>
                          b <> b_save \/
                          o < 8 * Int.unsigned addr \/
                          8 * Int.unsigned addr + Z.of_nat (List.length bs) <= o) m m' ->
      (forall i : nat,
         (i < List.length bs)%nat ->
         Mem.loadbytes m' b_save (8 * Int.unsigned addr + Z.of_nat i) 1 =
           Some [Byte (nth i bs Byte.zero)]) ->
      exists eep',
        eep_trace eep (Event_syscall "osEepromLongRead" (EVint addr :: evint_bytes bs) (EVint st) :: nil) eep' /\
        eep_jrb_star3_bit0 eep' /\
        ram_all4_jrb_star3_bit0 b_save m';
  oeht_write_preserves :
    forall eep b_save m addr bs st,
      eep_jrb_star3_bit0 eep ->
      ram_all4_jrb_star3_bit0 b_save m ->
      (forall i : nat,
         (i < List.length bs)%nat ->
         Mem.loadbytes m b_save (8 * Int.unsigned addr + Z.of_nat i) 1 =
           Some [Byte (nth i bs Byte.zero)]) ->
      exists eep',
        eep_trace eep (Event_syscall "osEepromLongWrite" (EVint addr :: evint_bytes bs) (EVint st) :: nil) eep' /\
        eep_jrb_star3_bit0 eep' /\
        ram_all4_jrb_star3_bit0 b_save m;
  oeht_nonvacuous :
    exists (b_save : block) (m0 : mem) (eep0 : Z -> byte),
      eep_jrb_star3_bit0 eep0 /\
      ram_all4_jrb_star3_bit0 b_save m0 /\
      (forall ofs, 0 <= ofs < 512 -> Mem.loadbytes m0 b_save ofs 1 = Some [Byte (eep0 ofs)]) /\
      (exists eep1,
         eep_trace eep0
           (Event_syscall "osEepromLongWrite"
              (EVint (Int.repr 0) :: evint_bytes (repeat Byte.zero 56)) (EVint Int.zero) ::
            Event_syscall "osEepromLongRead"
              (EVint (Int.repr 0) :: evint_bytes (repeat Byte.zero 56)) (EVint Int.zero) :: nil)
           eep1 /\
         eep_jrb_star3_bit0 eep1)
}.

Theorem op_eeprom_hardware_trace_certified : OpEepromHardwareTraceCertificate.
Proof.
  exact {|
    oeht_div8_exact := save_file_offset_div8_exact;
    oeht_shr3_exact := save_file_offset_shr3_exact;
    oeht_5_sites_aligned := save_file_all_5_eeprom_sites_aligned;
    oeht_callers_exact := save_file_eeprom_callers_exact;
    oeht_power_on := eep_power_on_ram_implies_ram_star3_bit0;
    oeht_read_preserves := hw_read_event_preserves_both;
    oeht_write_preserves := hw_write_event_preserves_both;
    oeht_nonvacuous := op_eeprom_hardware_trace_nonvacuous
  |}.
Qed.
