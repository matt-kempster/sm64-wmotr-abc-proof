(* ========================================================================= *)
(* JRBTopSpec.v -- FROZEN Specification for JRB Star 3 (0xA, VERSION_JP)     *)
(*                                                                           *)
(* DO NOT WEAKEN OR EDIT THIS FILE TO MAKE GATE 6 PASS!                      *)
(* Gate 6 in `rocq/pipeline/audit_assumptions.sh` enforces that:             *)
(*   1. This file does NOT import or mention any custom step, action,        *)
(*      physics, region, invariant, or save-preservation predicates;         *)
(*   2. The top-level theorem has the EXACT type                             *)
(*      `JRBTopSpec.JRB_STAR3_0xA_SPEC`.                                     *)
(* ========================================================================= *)

From Coq Require Import ZArith List Bool Reals String.
From Flocq Require Import Core.Zaux Core.Generic_fmt IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import AST Integers Floats Values Memdata Memory Globalenvs Ctypes
  Events Clight ClightBigstep.
From SM64.Generated Require
  mario level_update level_script object_list_processor save_file
  math_util level_main_scripts.
From SM64.Proofs.Linked Require Import JRBLinkFull.
Import ListNotations.
Open Scope Z_scope.

(** Exact JRB Star 3 bit = 0 across all 4 save slots (8 primary+backup copies)
    in RAM (`gSaveBuffer`, 512 bytes: offsets `112*fi + 56*cp + 14`). *)
Definition spec_all4_jrb_star3_bit0 (b_save : block) (m : mem) : Prop :=
  forall fi cp : Z,
    0 <= fi < 4 -> 0 <= cp < 2 ->
    exists sb : int,
      Mem.load Mint8unsigned m b_save (112 * fi + 56 * cp + 14) = Some (Vint sb) /\
      Int.and sb (Int.repr 4) = Int.zero.

(** Plain 512-byte hardware EEPROM image has JRB Star 3 bit = 0 at the 8
    offsets `112*fi + 56*cp + 14` (`fi in 0..3`, `cp in 0..1`). *)
Definition spec_eeprom_jrb_star3_bit0 (eep : Z -> byte) : Prop :=
  forall fi cp : Z,
    0 <= fi < 4 -> 0 <= cp < 2 ->
    Int.and (Int.repr (Byte.unsigned (eep (112 * fi + 56 * cp + 14))))
            (Int.repr 4) = Int.zero.

(** Plain 512-byte hardware EEPROM write update: overwrites `[base .. base + len)`
    with `bs` and leaves all other EEPROM addresses unchanged. *)
Fixpoint spec_eeprom_apply_write
    (eep : Z -> byte) (base : Z) (bs : list byte) : Z -> byte :=
  match bs with
  | nil => eep
  | b :: rest =>
      fun a => if Z.eqb a base then b
               else spec_eeprom_apply_write eep (base + 1) rest a
  end.

(** Plain 512-byte hardware EEPROM state transition over a CompCert `Events.trace`:
    - `osEepromLongRead`: bytes returned in the syscall event MUST equal current
      EEPROM contents at `[8 * addr .. 8 * addr + len)`; EEPROM is unchanged.
    - `osEepromLongWrite`: overwrites EEPROM `[8 * addr .. 8 * addr + len)` with
      the bytes written from RAM.
    - All other CompCert events leave EEPROM contents unchanged. *)
Inductive spec_eeprom_trace :
    (Z -> byte) -> Events.trace -> (Z -> byte) -> Prop :=
  | Eep_nil : forall eep,
      spec_eeprom_trace eep nil eep
  | Eep_read : forall eep addr bs st rest eep',
      (forall i b,
         nth_error bs i = Some b ->
         eep (8 * Int.unsigned addr + Z.of_nat i) = b) ->
      spec_eeprom_trace eep rest eep' ->
      spec_eeprom_trace eep
        (Event_syscall "osEepromLongRead"%string
           (EVint addr :: map (fun b => EVint (Int.repr (Byte.unsigned b))) bs)
           (EVint st) :: rest) eep'
  | Eep_write : forall eep addr bs st rest eep',
      spec_eeprom_trace
        (spec_eeprom_apply_write eep (8 * Int.unsigned addr) bs)
        rest eep' ->
      spec_eeprom_trace eep
        (Event_syscall "osEepromLongWrite"%string
           (EVint addr :: map (fun b => EVint (Int.repr (Byte.unsigned b))) bs)
           (EVint st) :: rest) eep'
  | Eep_other : forall eep ev rest eep',
      (match ev with
       | Event_syscall s _ _ =>
           s <> "osEepromLongRead"%string /\ s <> "osEepromLongWrite"%string
       | _ => True
       end) ->
      spec_eeprom_trace eep rest eep' ->
      spec_eeprom_trace eep (ev :: rest) eep'.

(** Pure CompCert value / memory / trace hygiene helpers (zero gameplay predicates). *)
Definition spec_val_no_blk (b0 : block) (v : val) : Prop :=
  match v with
  | Vptr b _ => b <> b0
  | _ => True
  end.

Definition spec_mem_no_blk (b0 : block) (m : mem) : Prop :=
  forall b ofs sz bytes mv,
    Mem.loadbytes m b ofs sz = Some bytes ->
    In mv bytes ->
    match mv with
    | Fragment (Vptr bp _) _ _ => bp <> b0
    | _ => True
    end.

Definition spec_trace_no_eeprom (t : Events.trace) : Prop :=
  forall ev, In ev t ->
    match ev with
    | Event_syscall s _ _ =>
        s <> "osEepromLongRead"%string /\ s <> "osEepromLongWrite"%string
    | _ => True
    end.

(** Exact finite list of non-modeled unresolved externals in the 70-TU
    CompCert-linked SM64 program `JRBLinkFull.jrb_linked_full_70` (excluding
    `bzero`, `bcopy`, `sqrtf`, `sinf`, `cosf`, `osEepromLongRead`,
    `osEepromLongWrite`, which each have dedicated exact contracts below):
    - 44 genuine N64 libultra OS / hardware / libc / CompCert-debug calls;
    -  1 MIPS ASM decompressor (`decompress`) + 8 Goddard title-screen fns;
    -  3 snow-particle rendering fns from the sole excluded TU `envfx_snow`.
    ZERO blanket wildcard over SM64 C gameplay/audio/menu/camera code! *)
Definition spec_n64_os_hw_extcalls : list string :=
  [ "__builtin_debug"%string;
    "alSeqFileNew"%string;
    "decompress"%string;
    "guMtxF2L"%string; "guOrtho"%string; "guPerspective"%string;
    "guRotate"%string; "guScale"%string; "guTranslate"%string;
    "osAiGetLength"%string; "osAiSetFrequency"%string; "osAiSetNextBuffer"%string;
    "osContGetReadData"%string; "osContInit"%string; "osContStartReadData"%string;
    "osCreateMesgQueue"%string; "osCreatePiManager"%string; "osCreateThread"%string;
    "osCreateViManager"%string; "osEepromProbe"%string; "osGetTime"%string;
    "osInitialize"%string; "osInvalDCache"%string; "osInvalICache"%string;
    "osMapTLB"%string; "osPiStartDma"%string; "osRecvMesg"%string;
    "osSendMesg"%string; "osSetEventMesg"%string; "osSetThreadPri"%string;
    "osSetTime"%string; "osSpTaskLoad"%string; "osSpTaskStartGo"%string;
    "osSpTaskYield"%string; "osSpTaskYielded"%string; "osStartThread"%string;
    "osUnmapTLBAll"%string; "osViBlack"%string; "osViSetEvent"%string;
    "osViSetMode"%string; "osViSetSpecialFeatures"%string; "osViSwapBuffer"%string;
    "osWritebackDCache"%string; "osWritebackDCacheAll"%string;
    "sprintf"%string;
    "gd_add_to_heap"%string; "gd_copy_p1_contpad"%string; "gd_sfx_to_play"%string;
    "gd_vblank"%string; "gdm_gettestdl"%string; "gdm_init"%string;
    "gdm_maketestdl"%string; "gdm_setup"%string;
    "envfx_update_particles"%string; "orbit_from_positions"%string;
    "rotate_triangle_vertices"%string ].

(** Standard libc / IEEE-754 / N64 hardware-ABI external-function contract
    (zero custom gameplay, action, physics, region, or save-preservation
    predicates; no wildcard over SM64 C functions; `forall sg` covers
    `save_file.v`'s `AST.Xint8unsigned` param 2 on `osEepromLong{Read,Write}`). *)
Definition spec_extcall_abi_ok
    (ge : genv) (b_save bm b_pool : block) : Prop :=
  (* 1. `bzero`: writes pure zero bytes into `[o_dst .. o_dst + len)`. *)
  (forall sg vargs m t vres m',
     external_call (EF_external "bzero"%string sg) ge vargs m t vres m' ->
     exists b_dst o_dst len,
       vargs = Vptr b_dst o_dst :: Vint len :: nil /\
       t = E0 /\ vres = Vundef /\
       Mem.nextblock m' = Mem.nextblock m /\
       Mem.unchanged_on
         (fun b ofs =>
            b <> b_dst \/
            ofs < Ptrofs.unsigned o_dst \/
            Ptrofs.unsigned o_dst + Int.unsigned len <= ofs) m m' /\
       (forall ofs,
          Ptrofs.unsigned o_dst <= ofs < Ptrofs.unsigned o_dst + Int.unsigned len ->
          Mem.loadbytes m' b_dst ofs 1 = Some (Byte Byte.zero :: nil))) /\
  (* 2. `bcopy`: copies raw bytes `[o_src .. o_src + len)` -> `[o_dst .. o_dst + len)`. *)
  (forall sg vargs m t vres m',
     external_call (EF_external "bcopy"%string sg) ge vargs m t vres m' ->
     exists b_src o_src b_dst o_dst len,
       vargs = Vptr b_src o_src :: Vptr b_dst o_dst :: Vint len :: nil /\
       t = E0 /\ vres = Vundef /\
       Mem.nextblock m' = Mem.nextblock m /\
       Mem.unchanged_on
         (fun b ofs =>
            b <> b_dst \/
            ofs < Ptrofs.unsigned o_dst \/
            Ptrofs.unsigned o_dst + Int.unsigned len <= ofs) m m' /\
       (forall i,
          0 <= i < Int.unsigned len ->
          Mem.loadbytes m' b_dst (Ptrofs.unsigned o_dst + i) 1 =
          Mem.loadbytes m  b_src (Ptrofs.unsigned o_src + i) 1)) /\
  (* 3. `sqrtf`: IEEE-754 binary32 round-to-nearest-even square root, pure. *)
  (forall sg vargs m t vres m',
     external_call (EF_external "sqrtf"%string sg) ge vargs m t vres m' ->
     m' = m /\ t = E0 /\ (exists r0 : float32, vres = Vsingle r0) /\
     (forall x,
        vargs = Vsingle x :: nil ->
        Binary.is_finite 24 128 x = true ->
        (0 <= Binary.B2R 24 128 x)%R ->
        exists r : float32,
          vres = Vsingle r /\
          Binary.is_finite 24 128 r = true /\
          (0 <= Binary.B2R 24 128 r)%R /\
          Binary.B2R 24 128 r =
            Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
              (R_sqrt.sqrt (Binary.B2R 24 128 x)))) /\
  (* 4. `sinf` / `cosf`: pure IEEE-754 binary32 math. *)
  (forall name sg vargs m t vres m',
     (name = "sinf"%string \/ name = "cosf"%string) ->
     external_call (EF_external name sg) ge vargs m t vres m' ->
     m' = m /\ t = E0 /\ exists r : float32, vres = Vsingle r) /\
  (* 5. `osEepromLongRead`: plain 512-byte hardware EEPROM -> RAM transfer. *)
  (forall sg vargs m t vres m',
     external_call (EF_external "osEepromLongRead"%string sg) ge vargs m t vres m' ->
     exists mq addr b_dst o_dst nbytes (st : int),
       vargs = mq :: Vint addr :: Vptr b_dst o_dst :: Vint nbytes :: nil /\
       vres = Vint st /\
       Mem.nextblock m' = Mem.nextblock m /\
       ((m' = m /\ t = E0) \/
        (exists bs : list byte,
           Z.of_nat (List.length bs) = Int.signed nbytes /\
           0 <= Int.signed nbytes /\
           8 * Int.unsigned addr + Int.signed nbytes <= 512 /\
           t = (Event_syscall "osEepromLongRead"%string
                  (EVint addr :: map (fun b => EVint (Int.repr (Byte.unsigned b))) bs)
                  (EVint st) :: nil) /\
           Mem.unchanged_on
             (fun b ofs =>
                b <> b_dst \/
                ofs < Ptrofs.unsigned o_dst \/
                Ptrofs.unsigned o_dst + Int.signed nbytes <= ofs) m m' /\
           (forall i b,
              nth_error bs i = Some b ->
              Mem.loadbytes m' b_dst (Ptrofs.unsigned o_dst + Z.of_nat i) 1 =
                Some (Byte b :: nil))))) /\
  (* 6. `osEepromLongWrite`: plain RAM -> 512-byte hardware EEPROM transfer. *)
  (forall sg vargs m t vres m',
     external_call (EF_external "osEepromLongWrite"%string sg) ge vargs m t vres m' ->
     exists mq addr b_src o_src nbytes (st : int),
       vargs = mq :: Vint addr :: Vptr b_src o_src :: Vint nbytes :: nil /\
       vres = Vint st /\
       m' = m /\
       (t = E0 \/
        (exists bs : list byte,
           Z.of_nat (List.length bs) = Int.signed nbytes /\
           0 <= Int.signed nbytes /\
           8 * Int.unsigned addr + Int.signed nbytes <= 512 /\
           (forall i b,
              nth_error bs i = Some b ->
              Mem.loadbytes m b_src (Ptrofs.unsigned o_src + Z.of_nat i) 1 =
                Some (Byte b :: nil)) /\
           t = (Event_syscall "osEepromLongWrite"%string
                  (EVint addr :: map (fun b => EVint (Int.repr (Byte.unsigned b))) bs)
                  (EVint st) :: nil)))) /\
  (* 7. Explicit N64 OS / hardware / libc externals ONLY (no SM64 C wildcard). *)
  (forall name sg vargs m t vres m',
     In name spec_n64_os_hw_extcalls ->
     external_call (EF_external name sg) ge vargs m t vres m' ->
     spec_trace_no_eeprom t /\
     Mem.unchanged_on
       (fun b _ =>
          b = b_save \/ b = bm \/ b = b_pool \/
          (exists bsin, Genv.find_symbol ge math_util._gSineTable = Some bsin /\ b = bsin))
       m m' /\
     (forall b0,
        Mem.valid_block m b0 ->
        spec_mem_no_blk b0 m ->
        Forall (spec_val_no_blk b0) vargs ->
        Mem.unchanged_on (fun b _ => b = b0) m m' /\
        spec_mem_no_blk b0 m' /\ spec_val_no_blk b0 vres)) /\
  (* 8. Non-`EF_external` CompCert builtins (`EF_debug`, `EF_builtin`, `EF_runtime`, etc.). *)
  (forall ef vargs m t vres m',
     (match ef with EF_external _ _ => False | _ => True end) ->
     external_call ef ge vargs m t vres m' ->
     spec_trace_no_eeprom t /\
     (forall b0,
        Mem.valid_block m b0 ->
        spec_mem_no_blk b0 m ->
        Forall (spec_val_no_blk b0) vargs ->
        Mem.unchanged_on (fun b _ => b = b0) m m' /\
        spec_mem_no_blk b0 m' /\
        spec_val_no_blk b0 vres)).

Definition JRB_STAR3_0xA_SPEC : Prop :=
  forall (lp : Clight.program)
         (b_gm bm b_cur b_mobj b_pool b_save b_ctrl b_main : block)
         (m_init : mem)
         (mems : nat -> mem)
         (eeps : nat -> (Z -> byte))
         (addrs : nat -> val)
         (n : nat),
    (* 1. Real 70-TU CompCert-linked SM64 program + global symbol bindings *)
    JRBLinkFull.jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectPool = Some b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) mario._gControllers = Some b_ctrl ->
    Genv.find_symbol (globalenv lp) level_main_scripts._level_main_scripts_entry = Some b_main ->
    (* 2. Standard libc / IEEE-754 / N64 hardware-ABI extcall contract *)
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    (* 3. Power-on `Genv.init_mem` + ANY 512-byte EEPROM whose JRB Star 3 bit is 0 *)
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    spec_eeprom_jrb_star3_bit0 (eeps 0%nat) ->
    Mem.unchanged_on (fun b ofs => b <> b_save \/ ofs < 0 \/ 512 <= ofs) m_init (mems 0%nat) ->
    Mem.nextblock (mems 0%nat) = Mem.nextblock m_init ->
    (forall ofs, 0 <= ofs < 512 ->
       Mem.loadbytes (mems 0%nat) b_save ofs 1 = Some (Byte (eeps 0%nat ofs) :: nil)) ->
    (* 4. Real ROM level script entry point (`game_init.c:666,692`) *)
    addrs 0%nat = Vptr b_main Ptrofs.zero ->
    (* 5. Hardware 0xA controller inputs (`b_ctrl` ONLY; NO `m->input` assumption!)
          + plain 512-byte EEPROM trace + raw CompCert `ClightBigstep` frame steps *)
    (forall k : nat, (k < n)%nat ->
       exists (m_in : mem) (t : Events.trace) (vres : val),
         (* Pure-data hardware controller DMA into `b_ctrl` with A button = 0 *)
         Mem.unchanged_on (fun b _ => b <> b_ctrl) (mems k) m_in /\
         Mem.nextblock m_in = Mem.nextblock (mems k) /\
         (forall ofs bs,
            Mem.loadbytes m_in b_ctrl ofs 1 = Some bs ->
            Mem.loadbytes (mems k) b_ctrl ofs 1 <> Some bs ->
            exists b : byte, bs = Byte b :: nil) /\
         (exists bd bp : int,
            Mem.load Mint16unsigned m_in b_ctrl 16 = Some (Vint bd) /\
            Mem.load Mint16unsigned m_in b_ctrl 18 = Some (Vint bp) /\
            Int.and bd (Int.repr 32768) = Int.zero /\
            Int.and bp (Int.repr 32768) = Int.zero) /\
         (* Plain 512-byte hardware EEPROM state transition on trace `t` *)
         spec_eeprom_trace (eeps k) t (eeps (S k)) /\
         (* Raw CompCert `ClightBigstep.eval_funcall` frame step *)
         (ClightBigstep.eval_funcall function_entry2 (globalenv lp) m_in
            (Internal level_script.f_level_script_execute)
            (addrs k :: nil) t (mems (S k)) (addrs (S k)) \/
          (addrs (S k) = addrs k /\
           ((exists io_arg : int,
               ClightBigstep.eval_funcall function_entry2 (globalenv lp) m_in
                 (Internal level_update.f_lvl_init_or_update)
                 (Vint io_arg :: Vint Int.zero :: nil) t (mems (S k)) vres) \/
            ClightBigstep.eval_funcall function_entry2 (globalenv lp) m_in
              (Internal object_list_processor.f_update_objects)
              (Vint Int.zero :: nil) t (mems (S k)) vres \/
            (exists fi : int, 0 <= Int.signed fi < 4 /\
               ClightBigstep.eval_funcall function_entry2 (globalenv lp) m_in
                 (Internal save_file.f_save_file_erase)
                 (Vint fi :: nil) t (mems (S k)) vres) \/
            (exists src dst : int,
               0 <= Int.signed src < 4 /\ 0 <= Int.signed dst < 4 /\
               ClightBigstep.eval_funcall function_entry2 (globalenv lp) m_in
                 (Internal save_file.f_save_file_copy)
                 (Vint src :: Vint dst :: nil) t (mems (S k)) vres))))) ->
    (* Conclusion: after ANY n frames of 0xA play, JRB Star 3 bit is STILL 0 in
       ALL 4 slots of BOTH RAM (`gSaveBuffer`) AND 512-byte hardware EEPROM! *)
    spec_all4_jrb_star3_bit0 b_save (mems n) /\
    spec_eeprom_jrb_star3_bit0 (eeps n).
