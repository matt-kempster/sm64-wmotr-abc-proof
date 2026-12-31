(* ======================================================================
   GENERATED FILE -- DO NOT EDIT.
   Produced by: pipeline/clightgen.sh
   From source: vendor/sm64/lib/src/osTimer.c
   clightgen:   The CompCert CompCert AST generator, version 3.15
   Flags:       -normalize -nostdinc -fstruct-passing -Ivendor/sm64/include -Ivendor/sm64/build/us -Ivendor/sm64/build/us/include -Ivendor/sm64/src -Ivendor/sm64 -Ivendor/sm64/include/libc -DVERSION_US=1 -DF3DEX_GBI_2=1 -DF3DEX_GBI_SHARED=1 -D_FINALROM=1 -DTARGET_N64=1 -DNON_MATCHING=1 -DAVOID_UB=1 -D_LANGUAGE_C=1 (+ __stringlit_ -> __stringlit_libultra_osTimer_)
   Regenerate:  make regen   (output must be byte-identical)
   ====================================================================== *)
From Coq Require Import String List ZArith.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Module Info.
  Definition version := "3.15".
  Definition build_number := "".
  Definition build_tag := "".
  Definition build_branch := "".
  Definition arch := "powerpc".
  Definition model := "ppc32".
  Definition abi := "eabi".
  Definition bitsize := 32.
  Definition big_endian := true.
  Definition source_file := "vendor/sm64/lib/src/osTimer.c".
  Definition normalized := true.
End Info.

Definition _OSMesgQueue_s : ident := $"OSMesgQueue_s".
Definition _OSThread_s : ident := $"OSThread_s".
Definition _OSTimer_str : ident := $"OSTimer_str".
Definition __248 : ident := $"_anon_07a69785bc06".
Definition __249 : ident := $"_anon_a9a983b34860".
Definition __251 : ident := $"_anon_4f5eb5534ceb".
Definition __253 : ident := $"_anon_f4fa7cbf403d".
Definition ___builtin_ais_annot : ident := $"__builtin_ais_annot".
Definition ___builtin_annot : ident := $"__builtin_annot".
Definition ___builtin_annot_intval : ident := $"__builtin_annot_intval".
Definition ___builtin_atomic_compare_exchange : ident := $"__builtin_atomic_compare_exchange".
Definition ___builtin_atomic_exchange : ident := $"__builtin_atomic_exchange".
Definition ___builtin_atomic_load : ident := $"__builtin_atomic_load".
Definition ___builtin_bsel : ident := $"__builtin_bsel".
Definition ___builtin_bswap : ident := $"__builtin_bswap".
Definition ___builtin_bswap16 : ident := $"__builtin_bswap16".
Definition ___builtin_bswap32 : ident := $"__builtin_bswap32".
Definition ___builtin_bswap64 : ident := $"__builtin_bswap64".
Definition ___builtin_call_frame : ident := $"__builtin_call_frame".
Definition ___builtin_clz : ident := $"__builtin_clz".
Definition ___builtin_clzl : ident := $"__builtin_clzl".
Definition ___builtin_clzll : ident := $"__builtin_clzll".
Definition ___builtin_cmpb : ident := $"__builtin_cmpb".
Definition ___builtin_ctz : ident := $"__builtin_ctz".
Definition ___builtin_ctzl : ident := $"__builtin_ctzl".
Definition ___builtin_ctzll : ident := $"__builtin_ctzll".
Definition ___builtin_dcbf : ident := $"__builtin_dcbf".
Definition ___builtin_dcbi : ident := $"__builtin_dcbi".
Definition ___builtin_dcbtls : ident := $"__builtin_dcbtls".
Definition ___builtin_dcbz : ident := $"__builtin_dcbz".
Definition ___builtin_debug : ident := $"__builtin_debug".
Definition ___builtin_eieio : ident := $"__builtin_eieio".
Definition ___builtin_expect : ident := $"__builtin_expect".
Definition ___builtin_fabs : ident := $"__builtin_fabs".
Definition ___builtin_fabsf : ident := $"__builtin_fabsf".
Definition ___builtin_fcti : ident := $"__builtin_fcti".
Definition ___builtin_fmadd : ident := $"__builtin_fmadd".
Definition ___builtin_fmsub : ident := $"__builtin_fmsub".
Definition ___builtin_fnmadd : ident := $"__builtin_fnmadd".
Definition ___builtin_fnmsub : ident := $"__builtin_fnmsub".
Definition ___builtin_fres : ident := $"__builtin_fres".
Definition ___builtin_frsqrte : ident := $"__builtin_frsqrte".
Definition ___builtin_fsel : ident := $"__builtin_fsel".
Definition ___builtin_fsqrt : ident := $"__builtin_fsqrt".
Definition ___builtin_get_spr : ident := $"__builtin_get_spr".
Definition ___builtin_get_spr64 : ident := $"__builtin_get_spr64".
Definition ___builtin_icbi : ident := $"__builtin_icbi".
Definition ___builtin_icbtls : ident := $"__builtin_icbtls".
Definition ___builtin_isel : ident := $"__builtin_isel".
Definition ___builtin_isel64 : ident := $"__builtin_isel64".
Definition ___builtin_isync : ident := $"__builtin_isync".
Definition ___builtin_lwsync : ident := $"__builtin_lwsync".
Definition ___builtin_mbar : ident := $"__builtin_mbar".
Definition ___builtin_membar : ident := $"__builtin_membar".
Definition ___builtin_memcpy_aligned : ident := $"__builtin_memcpy_aligned".
Definition ___builtin_mr : ident := $"__builtin_mr".
Definition ___builtin_mulhd : ident := $"__builtin_mulhd".
Definition ___builtin_mulhdu : ident := $"__builtin_mulhdu".
Definition ___builtin_mulhw : ident := $"__builtin_mulhw".
Definition ___builtin_mulhwu : ident := $"__builtin_mulhwu".
Definition ___builtin_nop : ident := $"__builtin_nop".
Definition ___builtin_prefetch : ident := $"__builtin_prefetch".
Definition ___builtin_read16_reversed : ident := $"__builtin_read16_reversed".
Definition ___builtin_read32_reversed : ident := $"__builtin_read32_reversed".
Definition ___builtin_read64_reversed : ident := $"__builtin_read64_reversed".
Definition ___builtin_return_address : ident := $"__builtin_return_address".
Definition ___builtin_sel : ident := $"__builtin_sel".
Definition ___builtin_set_spr : ident := $"__builtin_set_spr".
Definition ___builtin_set_spr64 : ident := $"__builtin_set_spr64".
Definition ___builtin_sqrt : ident := $"__builtin_sqrt".
Definition ___builtin_sync : ident := $"__builtin_sync".
Definition ___builtin_sync_fetch_and_add : ident := $"__builtin_sync_fetch_and_add".
Definition ___builtin_trap : ident := $"__builtin_trap".
Definition ___builtin_uisel : ident := $"__builtin_uisel".
Definition ___builtin_uisel64 : ident := $"__builtin_uisel64".
Definition ___builtin_unreachable : ident := $"__builtin_unreachable".
Definition ___builtin_va_arg : ident := $"__builtin_va_arg".
Definition ___builtin_va_copy : ident := $"__builtin_va_copy".
Definition ___builtin_va_end : ident := $"__builtin_va_end".
Definition ___builtin_va_start : ident := $"__builtin_va_start".
Definition ___builtin_write16_reversed : ident := $"__builtin_write16_reversed".
Definition ___builtin_write32_reversed : ident := $"__builtin_write32_reversed".
Definition ___builtin_write64_reversed : ident := $"__builtin_write64_reversed".
Definition ___compcert_i64_dtos : ident := $"__compcert_i64_dtos".
Definition ___compcert_i64_dtou : ident := $"__compcert_i64_dtou".
Definition ___compcert_i64_sar : ident := $"__compcert_i64_sar".
Definition ___compcert_i64_sdiv : ident := $"__compcert_i64_sdiv".
Definition ___compcert_i64_shl : ident := $"__compcert_i64_shl".
Definition ___compcert_i64_shr : ident := $"__compcert_i64_shr".
Definition ___compcert_i64_smod : ident := $"__compcert_i64_smod".
Definition ___compcert_i64_smulh : ident := $"__compcert_i64_smulh".
Definition ___compcert_i64_stod : ident := $"__compcert_i64_stod".
Definition ___compcert_i64_stof : ident := $"__compcert_i64_stof".
Definition ___compcert_i64_udiv : ident := $"__compcert_i64_udiv".
Definition ___compcert_i64_umod : ident := $"__compcert_i64_umod".
Definition ___compcert_i64_umulh : ident := $"__compcert_i64_umulh".
Definition ___compcert_i64_utod : ident := $"__compcert_i64_utod".
Definition ___compcert_i64_utof : ident := $"__compcert_i64_utof".
Definition ___compcert_va_composite : ident := $"__compcert_va_composite".
Definition ___compcert_va_float64 : ident := $"__compcert_va_float64".
Definition ___compcert_va_int32 : ident := $"__compcert_va_int32".
Definition ___compcert_va_int64 : ident := $"__compcert_va_int64".
Definition ___osBaseCounter : ident := $"__osBaseCounter".
Definition ___osBaseTimer : ident := $"__osBaseTimer".
Definition ___osCurrentTime : ident := $"__osCurrentTime".
Definition ___osDisableInt : ident := $"__osDisableInt".
Definition ___osInsertTimer : ident := $"__osInsertTimer".
Definition ___osRestoreInt : ident := $"__osRestoreInt".
Definition ___osSetCompare : ident := $"__osSetCompare".
Definition ___osSetTimerIntr : ident := $"__osSetTimerIntr".
Definition ___osTimerCounter : ident := $"__osTimerCounter".
Definition ___osTimerInterrupt : ident := $"__osTimerInterrupt".
Definition ___osTimerList : ident := $"__osTimerList".
Definition ___osTimerServicesInit : ident := $"__osTimerServicesInit".
Definition ___osViIntrCount : ident := $"__osViIntrCount".
Definition _a0 : ident := $"a0".
Definition _a1 : ident := $"a1".
Definition _a2 : ident := $"a2".
Definition _a3 : ident := $"a3".
Definition _at : ident := $"at".
Definition _badvaddr : ident := $"badvaddr".
Definition _cause : ident := $"cause".
Definition _context : ident := $"context".
Definition _count : ident := $"count".
Definition _elapsedCycles : ident := $"elapsedCycles".
Definition _f : ident := $"f".
Definition _f_even : ident := $"f_even".
Definition _f_odd : ident := $"f_odd".
Definition _first : ident := $"first".
Definition _flag : ident := $"flag".
Definition _flags : ident := $"flags".
Definition _fp : ident := $"fp".
Definition _fp0 : ident := $"fp0".
Definition _fp10 : ident := $"fp10".
Definition _fp12 : ident := $"fp12".
Definition _fp14 : ident := $"fp14".
Definition _fp16 : ident := $"fp16".
Definition _fp18 : ident := $"fp18".
Definition _fp2 : ident := $"fp2".
Definition _fp20 : ident := $"fp20".
Definition _fp22 : ident := $"fp22".
Definition _fp24 : ident := $"fp24".
Definition _fp26 : ident := $"fp26".
Definition _fp28 : ident := $"fp28".
Definition _fp30 : ident := $"fp30".
Definition _fp4 : ident := $"fp4".
Definition _fp6 : ident := $"fp6".
Definition _fp8 : ident := $"fp8".
Definition _fpcsr : ident := $"fpcsr".
Definition _fullqueue : ident := $"fullqueue".
Definition _gp : ident := $"gp".
Definition _hi : ident := $"hi".
Definition _id : ident := $"id".
Definition _interval : ident := $"interval".
Definition _lo : ident := $"lo".
Definition _main : ident := $"main".
Definition _mq : ident := $"mq".
Definition _msg : ident := $"msg".
Definition _msgCount : ident := $"msgCount".
Definition _mtqueue : ident := $"mtqueue".
Definition _newTime : ident := $"newTime".
Definition _next : ident := $"next".
Definition _osGetCount : ident := $"osGetCount".
Definition _osSendMesg : ident := $"osSendMesg".
Definition _pc : ident := $"pc".
Definition _prev : ident := $"prev".
Definition _priority : ident := $"priority".
Definition _queue : ident := $"queue".
Definition _ra : ident := $"ra".
Definition _rcp : ident := $"rcp".
Definition _remaining : ident := $"remaining".
Definition _s0 : ident := $"s0".
Definition _s1 : ident := $"s1".
Definition _s2 : ident := $"s2".
Definition _s3 : ident := $"s3".
Definition _s4 : ident := $"s4".
Definition _s5 : ident := $"s5".
Definition _s6 : ident := $"s6".
Definition _s7 : ident := $"s7".
Definition _s8 : ident := $"s8".
Definition _savedMask : ident := $"savedMask".
Definition _sp : ident := $"sp".
Definition _sr : ident := $"sr".
Definition _state : ident := $"state".
Definition _t : ident := $"t".
Definition _t0 : ident := $"t0".
Definition _t1 : ident := $"t1".
Definition _t2 : ident := $"t2".
Definition _t3 : ident := $"t3".
Definition _t4 : ident := $"t4".
Definition _t5 : ident := $"t5".
Definition _t6 : ident := $"t6".
Definition _t7 : ident := $"t7".
Definition _t8 : ident := $"t8".
Definition _t9 : ident := $"t9".
Definition _thprof : ident := $"thprof".
Definition _time : ident := $"time".
Definition _timep : ident := $"timep".
Definition _tlnext : ident := $"tlnext".
Definition _v0 : ident := $"v0".
Definition _v1 : ident := $"v1".
Definition _validCount : ident := $"validCount".
Definition _t'1 : ident := 128%positive.
Definition _t'10 : ident := 137%positive.
Definition _t'11 : ident := 138%positive.
Definition _t'12 : ident := 139%positive.
Definition _t'13 : ident := 140%positive.
Definition _t'14 : ident := 141%positive.
Definition _t'15 : ident := 142%positive.
Definition _t'16 : ident := 143%positive.
Definition _t'17 : ident := 144%positive.
Definition _t'18 : ident := 145%positive.
Definition _t'19 : ident := 146%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition v___osBaseTimer := {|
  gvar_info := (Tstruct _OSTimer_str noattr);
  gvar_init := (Init_space 32 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v___osTimerList := {|
  gvar_info := (tptr (Tstruct _OSTimer_str noattr));
  gvar_init := (Init_addrof ___osBaseTimer (Ptrofs.repr 0) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v___osCurrentTime := {|
  gvar_info := tulong;
  gvar_init := (Init_space 8 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v___osBaseCounter := {|
  gvar_info := tuint;
  gvar_init := (Init_space 4 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v___osViIntrCount := {|
  gvar_info := tuint;
  gvar_init := (Init_space 4 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v___osTimerCounter := {|
  gvar_info := tuint;
  gvar_init := (Init_space 4 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition f___osTimerServicesInit := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((_t'2, tulong) ::
               (_t'1, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'9, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'8, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'7, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'6, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'5, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'4, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'3, (tptr (Tstruct _OSTimer_str noattr))) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar ___osCurrentTime tulong) (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Sassign (Evar ___osBaseCounter tuint) (Econst_int (Int.repr 0) tint))
    (Ssequence
      (Sassign (Evar ___osViIntrCount tuint) (Econst_int (Int.repr 0) tint))
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'9
                (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
              (Sset _t'1
                (Ecast (Etempvar _t'9 (tptr (Tstruct _OSTimer_str noattr)))
                  (tptr (Tstruct _OSTimer_str noattr)))))
            (Ssequence
              (Sset _t'8
                (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
              (Sassign
                (Efield
                  (Ederef
                    (Etempvar _t'8 (tptr (Tstruct _OSTimer_str noattr)))
                    (Tstruct _OSTimer_str noattr)) _prev
                  (tptr (Tstruct _OSTimer_str noattr)))
                (Etempvar _t'1 (tptr (Tstruct _OSTimer_str noattr))))))
          (Ssequence
            (Sset _t'7
              (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
            (Sassign
              (Efield
                (Ederef (Etempvar _t'7 (tptr (Tstruct _OSTimer_str noattr)))
                  (Tstruct _OSTimer_str noattr)) _next
                (tptr (Tstruct _OSTimer_str noattr)))
              (Etempvar _t'1 (tptr (Tstruct _OSTimer_str noattr))))))
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'2 (Ecast (Econst_int (Int.repr 0) tint) tulong))
              (Ssequence
                (Sset _t'6
                  (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
                (Sassign
                  (Efield
                    (Ederef
                      (Etempvar _t'6 (tptr (Tstruct _OSTimer_str noattr)))
                      (Tstruct _OSTimer_str noattr)) _remaining tulong)
                  (Etempvar _t'2 tulong))))
            (Ssequence
              (Sset _t'5
                (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
              (Sassign
                (Efield
                  (Ederef
                    (Etempvar _t'5 (tptr (Tstruct _OSTimer_str noattr)))
                    (Tstruct _OSTimer_str noattr)) _interval tulong)
                (Etempvar _t'2 tulong))))
          (Ssequence
            (Ssequence
              (Sset _t'4
                (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
              (Sassign
                (Efield
                  (Ederef
                    (Etempvar _t'4 (tptr (Tstruct _OSTimer_str noattr)))
                    (Tstruct _OSTimer_str noattr)) _mq
                  (tptr (Tstruct _OSMesgQueue_s noattr)))
                (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))))
            (Ssequence
              (Sset _t'3
                (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
              (Sassign
                (Efield
                  (Ederef
                    (Etempvar _t'3 (tptr (Tstruct _OSTimer_str noattr)))
                    (Tstruct _OSTimer_str noattr)) _msg (tptr tvoid))
                (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))))))))))
|}.

Definition f___osTimerInterrupt := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((_t, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_count, tuint) :: (_elapsedCycles, tuint) :: (_t'1, tuint) ::
               (_t'19, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'18, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'17, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'16, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'15, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'14, tuint) :: (_t'13, tulong) :: (_t'12, tulong) ::
               (_t'11, tulong) ::
               (_t'10, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'9, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'8, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'7, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'6, (tptr tvoid)) ::
               (_t'5, (tptr (Tstruct _OSMesgQueue_s noattr))) ::
               (_t'4, (tptr (Tstruct _OSMesgQueue_s noattr))) ::
               (_t'3, tulong) :: (_t'2, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'17 (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
    (Ssequence
      (Sset _t'18
        (Efield
          (Ederef (Etempvar _t'17 (tptr (Tstruct _OSTimer_str noattr)))
            (Tstruct _OSTimer_str noattr)) _next
          (tptr (Tstruct _OSTimer_str noattr))))
      (Ssequence
        (Sset _t'19
          (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
        (Sifthenelse (Ebinop Oeq
                       (Etempvar _t'18 (tptr (Tstruct _OSTimer_str noattr)))
                       (Etempvar _t'19 (tptr (Tstruct _OSTimer_str noattr)))
                       tint)
          (Sreturn None)
          Sskip))))
  (Sloop
    (Ssequence
      Sskip
      (Ssequence
        (Ssequence
          (Sset _t'16
            (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
          (Sset _t
            (Efield
              (Ederef (Etempvar _t'16 (tptr (Tstruct _OSTimer_str noattr)))
                (Tstruct _OSTimer_str noattr)) _next
              (tptr (Tstruct _OSTimer_str noattr)))))
        (Ssequence
          (Ssequence
            (Sset _t'15
              (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
            (Sifthenelse (Ebinop Oeq
                           (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                           (Etempvar _t'15 (tptr (Tstruct _OSTimer_str noattr)))
                           tint)
              (Ssequence
                (Scall None
                  (Evar ___osSetCompare (Tfunction (tuint :: nil) tvoid
                                          cc_default))
                  ((Econst_int (Int.repr 0) tint) :: nil))
                (Ssequence
                  (Sassign (Evar ___osTimerCounter tuint)
                    (Econst_int (Int.repr 0) tint))
                  Sbreak))
              Sskip))
          (Ssequence
            (Ssequence
              (Scall (Some _t'1)
                (Evar _osGetCount (Tfunction nil tuint cc_default)) nil)
              (Sset _count (Etempvar _t'1 tuint)))
            (Ssequence
              (Ssequence
                (Sset _t'14 (Evar ___osTimerCounter tuint))
                (Sset _elapsedCycles
                  (Ebinop Osub (Etempvar _count tuint) (Etempvar _t'14 tuint)
                    tuint)))
              (Ssequence
                (Sassign (Evar ___osTimerCounter tuint)
                  (Etempvar _count tuint))
                (Ssequence
                  (Ssequence
                    (Sset _t'11
                      (Efield
                        (Ederef
                          (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                          (Tstruct _OSTimer_str noattr)) _remaining tulong))
                    (Sifthenelse (Ebinop Olt (Etempvar _elapsedCycles tuint)
                                   (Etempvar _t'11 tulong) tint)
                      (Ssequence
                        (Ssequence
                          (Sset _t'13
                            (Efield
                              (Ederef
                                (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                                (Tstruct _OSTimer_str noattr)) _remaining
                              tulong))
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                                (Tstruct _OSTimer_str noattr)) _remaining
                              tulong)
                            (Ebinop Osub (Etempvar _t'13 tulong)
                              (Etempvar _elapsedCycles tuint) tulong)))
                        (Ssequence
                          (Ssequence
                            (Sset _t'12
                              (Efield
                                (Ederef
                                  (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                                  (Tstruct _OSTimer_str noattr)) _remaining
                                tulong))
                            (Scall None
                              (Evar ___osSetTimerIntr (Tfunction
                                                        (tulong :: nil) tvoid
                                                        cc_default))
                              ((Etempvar _t'12 tulong) :: nil)))
                          Sbreak))
                      Sskip))
                  (Ssequence
                    (Ssequence
                      (Sset _t'9
                        (Efield
                          (Ederef
                            (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                            (Tstruct _OSTimer_str noattr)) _prev
                          (tptr (Tstruct _OSTimer_str noattr))))
                      (Ssequence
                        (Sset _t'10
                          (Efield
                            (Ederef
                              (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                              (Tstruct _OSTimer_str noattr)) _next
                            (tptr (Tstruct _OSTimer_str noattr))))
                        (Sassign
                          (Efield
                            (Ederef
                              (Etempvar _t'9 (tptr (Tstruct _OSTimer_str noattr)))
                              (Tstruct _OSTimer_str noattr)) _next
                            (tptr (Tstruct _OSTimer_str noattr)))
                          (Etempvar _t'10 (tptr (Tstruct _OSTimer_str noattr))))))
                    (Ssequence
                      (Ssequence
                        (Sset _t'7
                          (Efield
                            (Ederef
                              (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                              (Tstruct _OSTimer_str noattr)) _next
                            (tptr (Tstruct _OSTimer_str noattr))))
                        (Ssequence
                          (Sset _t'8
                            (Efield
                              (Ederef
                                (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                                (Tstruct _OSTimer_str noattr)) _prev
                              (tptr (Tstruct _OSTimer_str noattr))))
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _t'7 (tptr (Tstruct _OSTimer_str noattr)))
                                (Tstruct _OSTimer_str noattr)) _prev
                              (tptr (Tstruct _OSTimer_str noattr)))
                            (Etempvar _t'8 (tptr (Tstruct _OSTimer_str noattr))))))
                      (Ssequence
                        (Sassign
                          (Efield
                            (Ederef
                              (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                              (Tstruct _OSTimer_str noattr)) _next
                            (tptr (Tstruct _OSTimer_str noattr)))
                          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                        (Ssequence
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                                (Tstruct _OSTimer_str noattr)) _prev
                              (tptr (Tstruct _OSTimer_str noattr)))
                            (Ecast (Econst_int (Int.repr 0) tint)
                              (tptr tvoid)))
                          (Ssequence
                            (Ssequence
                              (Sset _t'4
                                (Efield
                                  (Ederef
                                    (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                                    (Tstruct _OSTimer_str noattr)) _mq
                                  (tptr (Tstruct _OSMesgQueue_s noattr))))
                              (Sifthenelse (Ebinop One
                                             (Etempvar _t'4 (tptr (Tstruct _OSMesgQueue_s noattr)))
                                             (Ecast
                                               (Econst_int (Int.repr 0) tint)
                                               (tptr tvoid)) tint)
                                (Ssequence
                                  (Sset _t'5
                                    (Efield
                                      (Ederef
                                        (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                                        (Tstruct _OSTimer_str noattr)) _mq
                                      (tptr (Tstruct _OSMesgQueue_s noattr))))
                                  (Ssequence
                                    (Sset _t'6
                                      (Efield
                                        (Ederef
                                          (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                                          (Tstruct _OSTimer_str noattr)) _msg
                                        (tptr tvoid)))
                                    (Scall None
                                      (Evar _osSendMesg (Tfunction
                                                          ((tptr (Tstruct _OSMesgQueue_s noattr)) ::
                                                           (tptr tvoid) ::
                                                           tint :: nil) tint
                                                          cc_default))
                                      ((Etempvar _t'5 (tptr (Tstruct _OSMesgQueue_s noattr))) ::
                                       (Etempvar _t'6 (tptr tvoid)) ::
                                       (Econst_int (Int.repr 0) tint) :: nil))))
                                Sskip))
                            (Ssequence
                              (Sset _t'2
                                (Efield
                                  (Ederef
                                    (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                                    (Tstruct _OSTimer_str noattr)) _interval
                                  tulong))
                              (Sifthenelse (Ebinop One (Etempvar _t'2 tulong)
                                             (Econst_int (Int.repr 0) tint)
                                             tint)
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'3
                                      (Efield
                                        (Ederef
                                          (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                                          (Tstruct _OSTimer_str noattr))
                                        _interval tulong))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                                          (Tstruct _OSTimer_str noattr))
                                        _remaining tulong)
                                      (Etempvar _t'3 tulong)))
                                  (Scall None
                                    (Evar ___osInsertTimer (Tfunction
                                                             ((tptr (Tstruct _OSTimer_str noattr)) ::
                                                              nil) tulong
                                                             cc_default))
                                    ((Etempvar _t (tptr (Tstruct _OSTimer_str noattr))) ::
                                     nil)))
                                Sskip))))))))))))))
    Sskip))
|}.

Definition f___osSetTimerIntr := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_time, tulong) :: nil);
  fn_vars := nil;
  fn_temps := ((_newTime, tulong) :: (_savedMask, tint) :: (_t'2, tuint) ::
               (_t'1, tint) :: (_t'3, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1) (Evar ___osDisableInt (Tfunction nil tint cc_default))
      nil)
    (Sset _savedMask (Etempvar _t'1 tint)))
  (Ssequence
    (Ssequence
      (Scall (Some _t'2) (Evar _osGetCount (Tfunction nil tuint cc_default))
        nil)
      (Sassign (Evar ___osTimerCounter tuint) (Etempvar _t'2 tuint)))
    (Ssequence
      (Ssequence
        (Sset _t'3 (Evar ___osTimerCounter tuint))
        (Sset _newTime
          (Ebinop Oadd (Etempvar _t'3 tuint) (Etempvar _time tulong) tulong)))
      (Ssequence
        (Scall None
          (Evar ___osSetCompare (Tfunction (tuint :: nil) tvoid cc_default))
          ((Etempvar _newTime tulong) :: nil))
        (Scall None
          (Evar ___osRestoreInt (Tfunction (tint :: nil) tvoid cc_default))
          ((Etempvar _savedMask tint) :: nil))))))
|}.

Definition f___osInsertTimer := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_t, (tptr (Tstruct _OSTimer_str noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_timep, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_time, tulong) :: (_savedMask, tint) :: (_t'2, tint) ::
               (_t'1, tint) ::
               (_t'10, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'9, tulong) ::
               (_t'8, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'7, tulong) :: (_t'6, tulong) ::
               (_t'5, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'4, (tptr (Tstruct _OSTimer_str noattr))) ::
               (_t'3, (tptr (Tstruct _OSTimer_str noattr))) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1) (Evar ___osDisableInt (Tfunction nil tint cc_default))
      nil)
    (Sset _savedMask (Etempvar _t'1 tint)))
  (Ssequence
    (Ssequence
      (Ssequence
        (Ssequence
          (Sset _t'10
            (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
          (Sset _timep
            (Efield
              (Ederef (Etempvar _t'10 (tptr (Tstruct _OSTimer_str noattr)))
                (Tstruct _OSTimer_str noattr)) _next
              (tptr (Tstruct _OSTimer_str noattr)))))
        (Sset _time
          (Efield
            (Ederef (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
              (Tstruct _OSTimer_str noattr)) _remaining tulong)))
      (Sloop
        (Ssequence
          (Ssequence
            (Sset _t'8
              (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
            (Sifthenelse (Ebinop One
                           (Etempvar _timep (tptr (Tstruct _OSTimer_str noattr)))
                           (Etempvar _t'8 (tptr (Tstruct _OSTimer_str noattr)))
                           tint)
              (Ssequence
                (Sset _t'9
                  (Efield
                    (Ederef
                      (Etempvar _timep (tptr (Tstruct _OSTimer_str noattr)))
                      (Tstruct _OSTimer_str noattr)) _remaining tulong))
                (Sset _t'2
                  (Ecast
                    (Ebinop Ogt (Etempvar _time tulong)
                      (Etempvar _t'9 tulong) tint) tbool)))
              (Sset _t'2 (Econst_int (Int.repr 0) tint))))
          (Sifthenelse (Etempvar _t'2 tint) Sskip Sbreak))
        (Ssequence
          (Ssequence
            (Sset _t'7
              (Efield
                (Ederef
                  (Etempvar _timep (tptr (Tstruct _OSTimer_str noattr)))
                  (Tstruct _OSTimer_str noattr)) _remaining tulong))
            (Sset _time
              (Ebinop Osub (Etempvar _time tulong) (Etempvar _t'7 tulong)
                tulong)))
          (Sset _timep
            (Efield
              (Ederef (Etempvar _timep (tptr (Tstruct _OSTimer_str noattr)))
                (Tstruct _OSTimer_str noattr)) _next
              (tptr (Tstruct _OSTimer_str noattr)))))))
    (Ssequence
      (Sassign
        (Efield
          (Ederef (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
            (Tstruct _OSTimer_str noattr)) _remaining tulong)
        (Etempvar _time tulong))
      (Ssequence
        (Ssequence
          (Sset _t'5
            (Evar ___osTimerList (tptr (Tstruct _OSTimer_str noattr))))
          (Sifthenelse (Ebinop One
                         (Etempvar _timep (tptr (Tstruct _OSTimer_str noattr)))
                         (Etempvar _t'5 (tptr (Tstruct _OSTimer_str noattr)))
                         tint)
            (Ssequence
              (Sset _t'6
                (Efield
                  (Ederef
                    (Etempvar _timep (tptr (Tstruct _OSTimer_str noattr)))
                    (Tstruct _OSTimer_str noattr)) _remaining tulong))
              (Sassign
                (Efield
                  (Ederef
                    (Etempvar _timep (tptr (Tstruct _OSTimer_str noattr)))
                    (Tstruct _OSTimer_str noattr)) _remaining tulong)
                (Ebinop Osub (Etempvar _t'6 tulong) (Etempvar _time tulong)
                  tulong)))
            Sskip))
        (Ssequence
          (Sassign
            (Efield
              (Ederef (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                (Tstruct _OSTimer_str noattr)) _next
              (tptr (Tstruct _OSTimer_str noattr)))
            (Etempvar _timep (tptr (Tstruct _OSTimer_str noattr))))
          (Ssequence
            (Ssequence
              (Sset _t'4
                (Efield
                  (Ederef
                    (Etempvar _timep (tptr (Tstruct _OSTimer_str noattr)))
                    (Tstruct _OSTimer_str noattr)) _prev
                  (tptr (Tstruct _OSTimer_str noattr))))
              (Sassign
                (Efield
                  (Ederef (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))
                    (Tstruct _OSTimer_str noattr)) _prev
                  (tptr (Tstruct _OSTimer_str noattr)))
                (Etempvar _t'4 (tptr (Tstruct _OSTimer_str noattr)))))
            (Ssequence
              (Ssequence
                (Sset _t'3
                  (Efield
                    (Ederef
                      (Etempvar _timep (tptr (Tstruct _OSTimer_str noattr)))
                      (Tstruct _OSTimer_str noattr)) _prev
                    (tptr (Tstruct _OSTimer_str noattr))))
                (Sassign
                  (Efield
                    (Ederef
                      (Etempvar _t'3 (tptr (Tstruct _OSTimer_str noattr)))
                      (Tstruct _OSTimer_str noattr)) _next
                    (tptr (Tstruct _OSTimer_str noattr)))
                  (Etempvar _t (tptr (Tstruct _OSTimer_str noattr)))))
              (Ssequence
                (Sassign
                  (Efield
                    (Ederef
                      (Etempvar _timep (tptr (Tstruct _OSTimer_str noattr)))
                      (Tstruct _OSTimer_str noattr)) _prev
                    (tptr (Tstruct _OSTimer_str noattr)))
                  (Etempvar _t (tptr (Tstruct _OSTimer_str noattr))))
                (Ssequence
                  (Scall None
                    (Evar ___osRestoreInt (Tfunction (tint :: nil) tvoid
                                            cc_default))
                    ((Etempvar _savedMask tint) :: nil))
                  (Sreturn (Some (Etempvar _time tulong))))))))))))
|}.

Definition composites : list composite_definition :=
(Composite __249 Struct
   (Member_plain _f_odd tfloat :: Member_plain _f_even tfloat :: nil)
   noattr ::
 Composite __248 Union (Member_plain _f (Tstruct __249 noattr) :: nil) noattr ::
 Composite __251 Struct
   (Member_plain _at tulong :: Member_plain _v0 tulong ::
    Member_plain _v1 tulong :: Member_plain _a0 tulong ::
    Member_plain _a1 tulong :: Member_plain _a2 tulong ::
    Member_plain _a3 tulong :: Member_plain _t0 tulong ::
    Member_plain _t1 tulong :: Member_plain _t2 tulong ::
    Member_plain _t3 tulong :: Member_plain _t4 tulong ::
    Member_plain _t5 tulong :: Member_plain _t6 tulong ::
    Member_plain _t7 tulong :: Member_plain _s0 tulong ::
    Member_plain _s1 tulong :: Member_plain _s2 tulong ::
    Member_plain _s3 tulong :: Member_plain _s4 tulong ::
    Member_plain _s5 tulong :: Member_plain _s6 tulong ::
    Member_plain _s7 tulong :: Member_plain _t8 tulong ::
    Member_plain _t9 tulong :: Member_plain _gp tulong ::
    Member_plain _sp tulong :: Member_plain _s8 tulong ::
    Member_plain _ra tulong :: Member_plain _lo tulong ::
    Member_plain _hi tulong :: Member_plain _sr tuint ::
    Member_plain _pc tuint :: Member_plain _cause tuint ::
    Member_plain _badvaddr tuint :: Member_plain _rcp tuint ::
    Member_plain _fpcsr tuint :: Member_plain _fp0 (Tunion __248 noattr) ::
    Member_plain _fp2 (Tunion __248 noattr) ::
    Member_plain _fp4 (Tunion __248 noattr) ::
    Member_plain _fp6 (Tunion __248 noattr) ::
    Member_plain _fp8 (Tunion __248 noattr) ::
    Member_plain _fp10 (Tunion __248 noattr) ::
    Member_plain _fp12 (Tunion __248 noattr) ::
    Member_plain _fp14 (Tunion __248 noattr) ::
    Member_plain _fp16 (Tunion __248 noattr) ::
    Member_plain _fp18 (Tunion __248 noattr) ::
    Member_plain _fp20 (Tunion __248 noattr) ::
    Member_plain _fp22 (Tunion __248 noattr) ::
    Member_plain _fp24 (Tunion __248 noattr) ::
    Member_plain _fp26 (Tunion __248 noattr) ::
    Member_plain _fp28 (Tunion __248 noattr) ::
    Member_plain _fp30 (Tunion __248 noattr) :: nil)
   noattr ::
 Composite __253 Struct
   (Member_plain _flag tuint :: Member_plain _count tuint ::
    Member_plain _time tulong :: nil)
   noattr ::
 Composite _OSThread_s Struct
   (Member_plain _next (tptr (Tstruct _OSThread_s noattr)) ::
    Member_plain _priority tint ::
    Member_plain _queue (tptr (tptr (Tstruct _OSThread_s noattr))) ::
    Member_plain _tlnext (tptr (Tstruct _OSThread_s noattr)) ::
    Member_plain _state tushort :: Member_plain _flags tushort ::
    Member_plain _id tint :: Member_plain _fp tint ::
    Member_plain _thprof (tptr (Tstruct __253 noattr)) ::
    Member_plain _context (Tstruct __251 noattr) :: nil)
   noattr ::
 Composite _OSMesgQueue_s Struct
   (Member_plain _mtqueue (tptr (Tstruct _OSThread_s noattr)) ::
    Member_plain _fullqueue (tptr (Tstruct _OSThread_s noattr)) ::
    Member_plain _validCount tint :: Member_plain _first tint ::
    Member_plain _msgCount tint :: Member_plain _msg (tptr (tptr tvoid)) ::
    nil)
   noattr ::
 Composite _OSTimer_str Struct
   (Member_plain _next (tptr (Tstruct _OSTimer_str noattr)) ::
    Member_plain _prev (tptr (Tstruct _OSTimer_str noattr)) ::
    Member_plain _interval tulong :: Member_plain _remaining tulong ::
    Member_plain _mq (tptr (Tstruct _OSMesgQueue_s noattr)) ::
    Member_plain _msg (tptr tvoid) :: nil)
   noattr :: nil).

Definition global_definitions : list (ident * globdef fundef type) :=
((___compcert_va_int32,
   Gfun(External (EF_runtime "__compcert_va_int32"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tvoid) :: nil) tuint cc_default)) ::
 (___compcert_va_int64,
   Gfun(External (EF_runtime "__compcert_va_int64"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr tvoid) :: nil) tulong cc_default)) ::
 (___compcert_va_float64,
   Gfun(External (EF_runtime "__compcert_va_float64"
                   (mksignature (AST.Xptr :: nil) AST.Xfloat cc_default))
     ((tptr tvoid) :: nil) tdouble cc_default)) ::
 (___compcert_va_composite,
   Gfun(External (EF_runtime "__compcert_va_composite"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xptr
                     cc_default)) ((tptr tvoid) :: tuint :: nil) (tptr tvoid)
     cc_default)) ::
 (___compcert_i64_dtos,
   Gfun(External (EF_runtime "__compcert_i64_dtos"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tlong cc_default)) ::
 (___compcert_i64_dtou,
   Gfun(External (EF_runtime "__compcert_i64_dtou"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tulong cc_default)) ::
 (___compcert_i64_stod,
   Gfun(External (EF_runtime "__compcert_i64_stod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tlong :: nil) tdouble cc_default)) ::
 (___compcert_i64_utod,
   Gfun(External (EF_runtime "__compcert_i64_utod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tulong :: nil) tdouble cc_default)) ::
 (___compcert_i64_stof,
   Gfun(External (EF_runtime "__compcert_i64_stof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tlong :: nil) tfloat cc_default)) ::
 (___compcert_i64_utof,
   Gfun(External (EF_runtime "__compcert_i64_utof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tulong :: nil) tfloat cc_default)) ::
 (___compcert_i64_sdiv,
   Gfun(External (EF_runtime "__compcert_i64_sdiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_udiv,
   Gfun(External (EF_runtime "__compcert_i64_udiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_smod,
   Gfun(External (EF_runtime "__compcert_i64_smod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umod,
   Gfun(External (EF_runtime "__compcert_i64_umod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_shl,
   Gfun(External (EF_runtime "__compcert_i64_shl"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_shr,
   Gfun(External (EF_runtime "__compcert_i64_shr"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tulong :: tint :: nil) tulong cc_default)) ::
 (___compcert_i64_sar,
   Gfun(External (EF_runtime "__compcert_i64_sar"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_smulh,
   Gfun(External (EF_runtime "__compcert_i64_smulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umulh,
   Gfun(External (EF_runtime "__compcert_i64_umulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___builtin_ais_annot,
   Gfun(External (EF_builtin "__builtin_ais_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tuchar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_bswap64,
   Gfun(External (EF_builtin "__builtin_bswap64"
                   (mksignature (AST.Xlong :: nil) AST.Xlong cc_default))
     (tulong :: nil) tulong cc_default)) ::
 (___builtin_bswap,
   Gfun(External (EF_builtin "__builtin_bswap"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap32,
   Gfun(External (EF_builtin "__builtin_bswap32"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap16,
   Gfun(External (EF_builtin "__builtin_bswap16"
                   (mksignature (AST.Xint16unsigned :: nil)
                     AST.Xint16unsigned cc_default)) (tushort :: nil) tushort
     cc_default)) ::
 (___builtin_clz,
   Gfun(External (EF_builtin "__builtin_clz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_clzl,
   Gfun(External (EF_builtin "__builtin_clzl"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_clzll,
   Gfun(External (EF_builtin "__builtin_clzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctz,
   Gfun(External (EF_builtin "__builtin_ctz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_ctzl,
   Gfun(External (EF_builtin "__builtin_ctzl"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_ctzll,
   Gfun(External (EF_builtin "__builtin_ctzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_fabs,
   Gfun(External (EF_builtin "__builtin_fabs"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fabsf,
   Gfun(External (EF_builtin "__builtin_fabsf"
                   (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
     (tfloat :: nil) tfloat cc_default)) ::
 (___builtin_fsqrt,
   Gfun(External (EF_builtin "__builtin_fsqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_sqrt,
   Gfun(External (EF_builtin "__builtin_sqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_memcpy_aligned,
   Gfun(External (EF_builtin "__builtin_memcpy_aligned"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xint :: AST.Xint :: nil)
                     AST.Xvoid cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tuint :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_sel,
   Gfun(External (EF_builtin "__builtin_sel"
                   (mksignature (AST.Xbool :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tbool :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot,
   Gfun(External (EF_builtin "__builtin_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tuchar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot_intval,
   Gfun(External (EF_builtin "__builtin_annot_intval"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default)) ((tptr tuchar) :: tint :: nil) tint
     cc_default)) ::
 (___builtin_membar,
   Gfun(External (EF_builtin "__builtin_membar"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_va_start,
   Gfun(External (EF_builtin "__builtin_va_start"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_va_arg,
   Gfun(External (EF_builtin "__builtin_va_arg"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_va_copy,
   Gfun(External (EF_builtin "__builtin_va_copy"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
     cc_default)) ::
 (___builtin_va_end,
   Gfun(External (EF_builtin "__builtin_va_end"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_unreachable,
   Gfun(External (EF_builtin "__builtin_unreachable"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_expect,
   Gfun(External (EF_builtin "__builtin_expect"
                   (mksignature (AST.Xint :: AST.Xint :: nil) AST.Xint
                     cc_default)) (tint :: tint :: nil) tint cc_default)) ::
 (___builtin_mulhw,
   Gfun(External (EF_builtin "__builtin_mulhw"
                   (mksignature (AST.Xint :: AST.Xint :: nil) AST.Xint
                     cc_default)) (tint :: tint :: nil) tint cc_default)) ::
 (___builtin_mulhwu,
   Gfun(External (EF_builtin "__builtin_mulhwu"
                   (mksignature (AST.Xint :: AST.Xint :: nil) AST.Xint
                     cc_default)) (tuint :: tuint :: nil) tuint cc_default)) ::
 (___builtin_cmpb,
   Gfun(External (EF_builtin "__builtin_cmpb"
                   (mksignature (AST.Xint :: AST.Xint :: nil) AST.Xint
                     cc_default)) (tuint :: tuint :: nil) tuint cc_default)) ::
 (___builtin_mulhd,
   Gfun(External (EF_builtin "__builtin_mulhd"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___builtin_mulhdu,
   Gfun(External (EF_builtin "__builtin_mulhdu"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___builtin_fmadd,
   Gfun(External (EF_builtin "__builtin_fmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmsub,
   Gfun(External (EF_builtin "__builtin_fmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmadd,
   Gfun(External (EF_builtin "__builtin_fnmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmsub,
   Gfun(External (EF_builtin "__builtin_fnmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_frsqrte,
   Gfun(External (EF_builtin "__builtin_frsqrte"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fres,
   Gfun(External (EF_builtin "__builtin_fres"
                   (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
     (tfloat :: nil) tfloat cc_default)) ::
 (___builtin_fsel,
   Gfun(External (EF_builtin "__builtin_fsel"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fcti,
   Gfun(External (EF_builtin "__builtin_fcti"
                   (mksignature (AST.Xfloat :: nil) AST.Xint cc_default))
     (tdouble :: nil) tint cc_default)) ::
 (___builtin_read16_reversed,
   Gfun(External (EF_builtin "__builtin_read16_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint16unsigned
                     cc_default)) ((tptr tushort) :: nil) tushort
     cc_default)) ::
 (___builtin_read32_reversed,
   Gfun(External (EF_builtin "__builtin_read32_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tuint) :: nil) tuint cc_default)) ::
 (___builtin_write16_reversed,
   Gfun(External (EF_builtin "__builtin_write16_reversed"
                   (mksignature (AST.Xptr :: AST.Xint16unsigned :: nil)
                     AST.Xvoid cc_default))
     ((tptr tushort) :: tushort :: nil) tvoid cc_default)) ::
 (___builtin_write32_reversed,
   Gfun(External (EF_builtin "__builtin_write32_reversed"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tuint) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_read64_reversed,
   Gfun(External (EF_builtin "__builtin_read64_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr tulong) :: nil) tulong cc_default)) ::
 (___builtin_write64_reversed,
   Gfun(External (EF_builtin "__builtin_write64_reversed"
                   (mksignature (AST.Xptr :: AST.Xlong :: nil) AST.Xvoid
                     cc_default)) ((tptr tulong) :: tulong :: nil) tvoid
     cc_default)) ::
 (___builtin_eieio,
   Gfun(External (EF_builtin "__builtin_eieio"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_sync,
   Gfun(External (EF_builtin "__builtin_sync"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_isync,
   Gfun(External (EF_builtin "__builtin_isync"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_lwsync,
   Gfun(External (EF_builtin "__builtin_lwsync"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_mbar,
   Gfun(External (EF_builtin "__builtin_mbar"
                   (mksignature (AST.Xint :: nil) AST.Xvoid cc_default))
     (tint :: nil) tvoid cc_default)) ::
 (___builtin_trap,
   Gfun(External (EF_builtin "__builtin_trap"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_dcbf,
   Gfun(External (EF_builtin "__builtin_dcbf"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_dcbi,
   Gfun(External (EF_builtin "__builtin_dcbi"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_icbi,
   Gfun(External (EF_builtin "__builtin_icbi"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_prefetch,
   Gfun(External (EF_builtin "__builtin_prefetch"
                   (mksignature (AST.Xptr :: AST.Xint :: AST.Xint :: nil)
                     AST.Xvoid cc_default))
     ((tptr tvoid) :: tint :: tint :: nil) tvoid cc_default)) ::
 (___builtin_dcbtls,
   Gfun(External (EF_builtin "__builtin_dcbtls"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: tint :: nil) tvoid
     cc_default)) ::
 (___builtin_icbtls,
   Gfun(External (EF_builtin "__builtin_icbtls"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: tint :: nil) tvoid
     cc_default)) ::
 (___builtin_dcbz,
   Gfun(External (EF_builtin "__builtin_dcbz"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_get_spr,
   Gfun(External (EF_builtin "__builtin_get_spr"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tint :: nil) tuint cc_default)) ::
 (___builtin_set_spr,
   Gfun(External (EF_builtin "__builtin_set_spr"
                   (mksignature (AST.Xint :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) (tint :: tuint :: nil) tvoid cc_default)) ::
 (___builtin_get_spr64,
   Gfun(External (EF_builtin "__builtin_get_spr64"
                   (mksignature (AST.Xint :: nil) AST.Xlong cc_default))
     (tint :: nil) tulong cc_default)) ::
 (___builtin_set_spr64,
   Gfun(External (EF_builtin "__builtin_set_spr64"
                   (mksignature (AST.Xint :: AST.Xlong :: nil) AST.Xvoid
                     cc_default)) (tint :: tulong :: nil) tvoid cc_default)) ::
 (___builtin_mr,
   Gfun(External (EF_builtin "__builtin_mr"
                   (mksignature (AST.Xint :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) (tint :: tint :: nil) tvoid cc_default)) ::
 (___builtin_call_frame,
   Gfun(External (EF_builtin "__builtin_call_frame"
                   (mksignature nil AST.Xptr cc_default)) nil (tptr tvoid)
     cc_default)) ::
 (___builtin_return_address,
   Gfun(External (EF_builtin "__builtin_return_address"
                   (mksignature nil AST.Xptr cc_default)) nil (tptr tvoid)
     cc_default)) ::
 (___builtin_isel,
   Gfun(External (EF_builtin "__builtin_isel"
                   (mksignature (AST.Xbool :: AST.Xint :: AST.Xint :: nil)
                     AST.Xint cc_default)) (tbool :: tint :: tint :: nil)
     tint cc_default)) ::
 (___builtin_uisel,
   Gfun(External (EF_builtin "__builtin_uisel"
                   (mksignature (AST.Xbool :: AST.Xint :: AST.Xint :: nil)
                     AST.Xint cc_default)) (tbool :: tuint :: tuint :: nil)
     tuint cc_default)) ::
 (___builtin_isel64,
   Gfun(External (EF_builtin "__builtin_isel64"
                   (mksignature (AST.Xbool :: AST.Xlong :: AST.Xlong :: nil)
                     AST.Xlong cc_default)) (tbool :: tlong :: tlong :: nil)
     tlong cc_default)) ::
 (___builtin_uisel64,
   Gfun(External (EF_builtin "__builtin_uisel64"
                   (mksignature (AST.Xbool :: AST.Xlong :: AST.Xlong :: nil)
                     AST.Xlong cc_default))
     (tbool :: tulong :: tulong :: nil) tulong cc_default)) ::
 (___builtin_bsel,
   Gfun(External (EF_builtin "__builtin_bsel"
                   (mksignature (AST.Xbool :: AST.Xbool :: AST.Xbool :: nil)
                     AST.Xbool cc_default)) (tbool :: tbool :: tbool :: nil)
     tbool cc_default)) ::
 (___builtin_nop,
   Gfun(External (EF_builtin "__builtin_nop"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_atomic_exchange,
   Gfun(External (EF_builtin "__builtin_atomic_exchange"
                   (mksignature (AST.Xptr :: AST.Xptr :: AST.Xptr :: nil)
                     AST.Xvoid cc_default))
     ((tptr tint) :: (tptr tint) :: (tptr tint) :: nil) tvoid cc_default)) ::
 (___builtin_atomic_load,
   Gfun(External (EF_builtin "__builtin_atomic_load"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default)) ((tptr tint) :: (tptr tint) :: nil) tvoid
     cc_default)) ::
 (___builtin_atomic_compare_exchange,
   Gfun(External (EF_builtin "__builtin_atomic_compare_exchange"
                   (mksignature (AST.Xptr :: AST.Xptr :: AST.Xptr :: nil)
                     AST.Xbool cc_default))
     ((tptr tint) :: (tptr tint) :: (tptr tint) :: nil) tbool cc_default)) ::
 (___builtin_sync_fetch_and_add,
   Gfun(External (EF_builtin "__builtin_sync_fetch_and_add"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default)) ((tptr tint) :: tint :: nil) tint
     cc_default)) ::
 (___builtin_debug,
   Gfun(External (EF_external "__builtin_debug"
                   (mksignature (AST.Xint :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tint :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (_osGetCount,
   Gfun(External (EF_external "osGetCount"
                   (mksignature nil AST.Xint cc_default)) nil tuint
     cc_default)) ::
 (_osSendMesg,
   Gfun(External (EF_external "osSendMesg"
                   (mksignature (AST.Xptr :: AST.Xptr :: AST.Xint :: nil)
                     AST.Xint cc_default))
     ((tptr (Tstruct _OSMesgQueue_s noattr)) :: (tptr tvoid) :: tint :: nil)
     tint cc_default)) ::
 (___osDisableInt,
   Gfun(External (EF_external "__osDisableInt"
                   (mksignature nil AST.Xint cc_default)) nil tint
     cc_default)) ::
 (___osRestoreInt,
   Gfun(External (EF_external "__osRestoreInt"
                   (mksignature (AST.Xint :: nil) AST.Xvoid cc_default))
     (tint :: nil) tvoid cc_default)) ::
 (___osSetCompare,
   Gfun(External (EF_external "__osSetCompare"
                   (mksignature (AST.Xint :: nil) AST.Xvoid cc_default))
     (tuint :: nil) tvoid cc_default)) ::
 (___osBaseTimer, Gvar v___osBaseTimer) ::
 (___osTimerList, Gvar v___osTimerList) ::
 (___osCurrentTime, Gvar v___osCurrentTime) ::
 (___osBaseCounter, Gvar v___osBaseCounter) ::
 (___osViIntrCount, Gvar v___osViIntrCount) ::
 (___osTimerCounter, Gvar v___osTimerCounter) ::
 (___osTimerServicesInit, Gfun(Internal f___osTimerServicesInit)) ::
 (___osTimerInterrupt, Gfun(Internal f___osTimerInterrupt)) ::
 (___osSetTimerIntr, Gfun(Internal f___osSetTimerIntr)) ::
 (___osInsertTimer, Gfun(Internal f___osInsertTimer)) :: nil).

Definition public_idents : list ident :=
(___osInsertTimer :: ___osSetTimerIntr :: ___osTimerInterrupt ::
 ___osTimerServicesInit :: ___osTimerCounter :: ___osViIntrCount ::
 ___osBaseCounter :: ___osCurrentTime :: ___osTimerList :: ___osBaseTimer ::
 ___osSetCompare :: ___osRestoreInt :: ___osDisableInt :: _osSendMesg ::
 _osGetCount :: ___builtin_debug :: ___builtin_sync_fetch_and_add ::
 ___builtin_atomic_compare_exchange :: ___builtin_atomic_load ::
 ___builtin_atomic_exchange :: ___builtin_nop :: ___builtin_bsel ::
 ___builtin_uisel64 :: ___builtin_isel64 :: ___builtin_uisel ::
 ___builtin_isel :: ___builtin_return_address :: ___builtin_call_frame ::
 ___builtin_mr :: ___builtin_set_spr64 :: ___builtin_get_spr64 ::
 ___builtin_set_spr :: ___builtin_get_spr :: ___builtin_dcbz ::
 ___builtin_icbtls :: ___builtin_dcbtls :: ___builtin_prefetch ::
 ___builtin_icbi :: ___builtin_dcbi :: ___builtin_dcbf :: ___builtin_trap ::
 ___builtin_mbar :: ___builtin_lwsync :: ___builtin_isync ::
 ___builtin_sync :: ___builtin_eieio :: ___builtin_write64_reversed ::
 ___builtin_read64_reversed :: ___builtin_write32_reversed ::
 ___builtin_write16_reversed :: ___builtin_read32_reversed ::
 ___builtin_read16_reversed :: ___builtin_fcti :: ___builtin_fsel ::
 ___builtin_fres :: ___builtin_frsqrte :: ___builtin_fnmsub ::
 ___builtin_fnmadd :: ___builtin_fmsub :: ___builtin_fmadd ::
 ___builtin_mulhdu :: ___builtin_mulhd :: ___builtin_cmpb ::
 ___builtin_mulhwu :: ___builtin_mulhw :: ___builtin_expect ::
 ___builtin_unreachable :: ___builtin_va_end :: ___builtin_va_copy ::
 ___builtin_va_arg :: ___builtin_va_start :: ___builtin_membar ::
 ___builtin_annot_intval :: ___builtin_annot :: ___builtin_sel ::
 ___builtin_memcpy_aligned :: ___builtin_sqrt :: ___builtin_fsqrt ::
 ___builtin_fabsf :: ___builtin_fabs :: ___builtin_ctzll ::
 ___builtin_ctzl :: ___builtin_ctz :: ___builtin_clzll :: ___builtin_clzl ::
 ___builtin_clz :: ___builtin_bswap16 :: ___builtin_bswap32 ::
 ___builtin_bswap :: ___builtin_bswap64 :: ___builtin_ais_annot ::
 ___compcert_i64_umulh :: ___compcert_i64_smulh :: ___compcert_i64_sar ::
 ___compcert_i64_shr :: ___compcert_i64_shl :: ___compcert_i64_umod ::
 ___compcert_i64_smod :: ___compcert_i64_udiv :: ___compcert_i64_sdiv ::
 ___compcert_i64_utof :: ___compcert_i64_stof :: ___compcert_i64_utod ::
 ___compcert_i64_stod :: ___compcert_i64_dtou :: ___compcert_i64_dtos ::
 ___compcert_va_composite :: ___compcert_va_float64 ::
 ___compcert_va_int64 :: ___compcert_va_int32 :: nil).

Definition prog : Clight.program := 
  mkprogram composites global_definitions public_idents _main Logic.I.


