(* ======================================================================
   GENERATED FILE -- DO NOT EDIT.
   Produced by: pipeline/clightgen.sh
   From source: vendor/sm64/lib/src/guLookAtRef.c
   clightgen:   The CompCert CompCert AST generator, version 3.15
   Flags:       -normalize -nostdinc -fstruct-passing -Ivendor/sm64/include -Ivendor/sm64/build/us -Ivendor/sm64/build/us/include -Ivendor/sm64/src -Ivendor/sm64 -Ivendor/sm64/include/libc -DVERSION_US=1 -DF3DEX_GBI_2=1 -DF3DEX_GBI_SHARED=1 -D_FINALROM=1 -DTARGET_N64=1 -DNON_MATCHING=1 -DAVOID_UB=1 -D_LANGUAGE_C=1 (+ __stringlit_ -> __stringlit_libultra_guLookAtRef_)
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
  Definition source_file := "vendor/sm64/lib/src/guLookAtRef.c".
  Definition normalized := true.
End Info.

Definition __472 : ident := $"_anon_6379328cdf8f".
Definition __478 : ident := $"_anon_f0b129a2d4ee".
Definition __484 : ident := $"_anon_fde0fdb019a2".
Definition __506 : ident := $"_anon_4514d38a30ee".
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
Definition _col : ident := $"col".
Definition _colc : ident := $"colc".
Definition _dir : ident := $"dir".
Definition _force_structure_alignment : ident := $"force_structure_alignment".
Definition _guLookAtReflect : ident := $"guLookAtReflect".
Definition _guLookAtReflectF : ident := $"guLookAtReflectF".
Definition _guMtxF2L : ident := $"guMtxF2L".
Definition _guMtxIdentF : ident := $"guMtxIdentF".
Definition _l : ident := $"l".
Definition _len : ident := $"len".
Definition _m : ident := $"m".
Definition _main : ident := $"main".
Definition _mf : ident := $"mf".
Definition _pad1 : ident := $"pad1".
Definition _pad2 : ident := $"pad2".
Definition _pad3 : ident := $"pad3".
Definition _sqrtf : ident := $"sqrtf".
Definition _xAt : ident := $"xAt".
Definition _xEye : ident := $"xEye".
Definition _xLook : ident := $"xLook".
Definition _xRight : ident := $"xRight".
Definition _xUp : ident := $"xUp".
Definition _yAt : ident := $"yAt".
Definition _yEye : ident := $"yEye".
Definition _yLook : ident := $"yLook".
Definition _yRight : ident := $"yRight".
Definition _yUp : ident := $"yUp".
Definition _zAt : ident := $"zAt".
Definition _zEye : ident := $"zEye".
Definition _zLook : ident := $"zLook".
Definition _zRight : ident := $"zRight".
Definition _zUp : ident := $"zUp".
Definition _t'1 : ident := 128%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition f_guLookAtReflectF := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_mf, (tptr (tarray tfloat 4))) ::
                (_l, (tptr (Tstruct __506 noattr))) :: (_xEye, tfloat) ::
                (_yEye, tfloat) :: (_zEye, tfloat) :: (_xAt, tfloat) ::
                (_yAt, tfloat) :: (_zAt, tfloat) :: (_xUp, tfloat) ::
                (_yUp, tfloat) :: (_zUp, tfloat) :: nil);
  fn_vars := nil;
  fn_temps := ((_len, tfloat) :: (_xLook, tfloat) :: (_yLook, tfloat) ::
               (_zLook, tfloat) :: (_xRight, tfloat) :: (_yRight, tfloat) ::
               (_zRight, tfloat) :: (_t'9, tdouble) :: (_t'8, tdouble) ::
               (_t'7, tdouble) :: (_t'6, tdouble) :: (_t'5, tdouble) ::
               (_t'4, tdouble) :: (_t'3, tfloat) :: (_t'2, tfloat) ::
               (_t'1, tfloat) :: nil);
  fn_body :=
(Ssequence
  (Scall None
    (Evar _guMtxIdentF (Tfunction ((tptr (tarray tfloat 4)) :: nil) tvoid
                         cc_default))
    ((Etempvar _mf (tptr (tarray tfloat 4))) :: nil))
  (Ssequence
    (Sset _xLook
      (Ebinop Osub (Etempvar _xAt tfloat) (Etempvar _xEye tfloat) tfloat))
    (Ssequence
      (Sset _yLook
        (Ebinop Osub (Etempvar _yAt tfloat) (Etempvar _yEye tfloat) tfloat))
      (Ssequence
        (Sset _zLook
          (Ebinop Osub (Etempvar _zAt tfloat) (Etempvar _zEye tfloat) tfloat))
        (Ssequence
          (Ssequence
            (Scall (Some _t'1)
              (Evar _sqrtf (Tfunction (tfloat :: nil) tfloat cc_default))
              ((Ebinop Oadd
                 (Ebinop Oadd
                   (Ebinop Omul (Etempvar _xLook tfloat)
                     (Etempvar _xLook tfloat) tfloat)
                   (Ebinop Omul (Etempvar _yLook tfloat)
                     (Etempvar _yLook tfloat) tfloat) tfloat)
                 (Ebinop Omul (Etempvar _zLook tfloat)
                   (Etempvar _zLook tfloat) tfloat) tfloat) :: nil))
            (Sset _len
              (Ecast
                (Ebinop Odiv
                  (Eunop Oneg
                    (Econst_float (Float.of_bits (Int64.repr 4607182418800017408)) tdouble)
                    tdouble) (Etempvar _t'1 tfloat) tdouble) tfloat)))
          (Ssequence
            (Sset _xLook
              (Ebinop Omul (Etempvar _xLook tfloat) (Etempvar _len tfloat)
                tfloat))
            (Ssequence
              (Sset _yLook
                (Ebinop Omul (Etempvar _yLook tfloat) (Etempvar _len tfloat)
                  tfloat))
              (Ssequence
                (Sset _zLook
                  (Ebinop Omul (Etempvar _zLook tfloat)
                    (Etempvar _len tfloat) tfloat))
                (Ssequence
                  (Sset _xRight
                    (Ebinop Osub
                      (Ebinop Omul (Etempvar _yUp tfloat)
                        (Etempvar _zLook tfloat) tfloat)
                      (Ebinop Omul (Etempvar _zUp tfloat)
                        (Etempvar _yLook tfloat) tfloat) tfloat))
                  (Ssequence
                    (Sset _yRight
                      (Ebinop Osub
                        (Ebinop Omul (Etempvar _zUp tfloat)
                          (Etempvar _xLook tfloat) tfloat)
                        (Ebinop Omul (Etempvar _xUp tfloat)
                          (Etempvar _zLook tfloat) tfloat) tfloat))
                    (Ssequence
                      (Sset _zRight
                        (Ebinop Osub
                          (Ebinop Omul (Etempvar _xUp tfloat)
                            (Etempvar _yLook tfloat) tfloat)
                          (Ebinop Omul (Etempvar _yUp tfloat)
                            (Etempvar _xLook tfloat) tfloat) tfloat))
                      (Ssequence
                        (Ssequence
                          (Scall (Some _t'2)
                            (Evar _sqrtf (Tfunction (tfloat :: nil) tfloat
                                           cc_default))
                            ((Ebinop Oadd
                               (Ebinop Oadd
                                 (Ebinop Omul (Etempvar _xRight tfloat)
                                   (Etempvar _xRight tfloat) tfloat)
                                 (Ebinop Omul (Etempvar _yRight tfloat)
                                   (Etempvar _yRight tfloat) tfloat) tfloat)
                               (Ebinop Omul (Etempvar _zRight tfloat)
                                 (Etempvar _zRight tfloat) tfloat) tfloat) ::
                             nil))
                          (Sset _len
                            (Ecast
                              (Ebinop Odiv
                                (Econst_float (Float.of_bits (Int64.repr 4607182418800017408)) tdouble)
                                (Etempvar _t'2 tfloat) tdouble) tfloat)))
                        (Ssequence
                          (Sset _xRight
                            (Ebinop Omul (Etempvar _xRight tfloat)
                              (Etempvar _len tfloat) tfloat))
                          (Ssequence
                            (Sset _yRight
                              (Ebinop Omul (Etempvar _yRight tfloat)
                                (Etempvar _len tfloat) tfloat))
                            (Ssequence
                              (Sset _zRight
                                (Ebinop Omul (Etempvar _zRight tfloat)
                                  (Etempvar _len tfloat) tfloat))
                              (Ssequence
                                (Sset _xUp
                                  (Ebinop Osub
                                    (Ebinop Omul (Etempvar _yLook tfloat)
                                      (Etempvar _zRight tfloat) tfloat)
                                    (Ebinop Omul (Etempvar _zLook tfloat)
                                      (Etempvar _yRight tfloat) tfloat)
                                    tfloat))
                                (Ssequence
                                  (Sset _yUp
                                    (Ebinop Osub
                                      (Ebinop Omul (Etempvar _zLook tfloat)
                                        (Etempvar _xRight tfloat) tfloat)
                                      (Ebinop Omul (Etempvar _xLook tfloat)
                                        (Etempvar _zRight tfloat) tfloat)
                                      tfloat))
                                  (Ssequence
                                    (Sset _zUp
                                      (Ebinop Osub
                                        (Ebinop Omul (Etempvar _xLook tfloat)
                                          (Etempvar _yRight tfloat) tfloat)
                                        (Ebinop Omul (Etempvar _yLook tfloat)
                                          (Etempvar _xRight tfloat) tfloat)
                                        tfloat))
                                    (Ssequence
                                      (Ssequence
                                        (Scall (Some _t'3)
                                          (Evar _sqrtf (Tfunction
                                                         (tfloat :: nil)
                                                         tfloat cc_default))
                                          ((Ebinop Oadd
                                             (Ebinop Oadd
                                               (Ebinop Omul
                                                 (Etempvar _xUp tfloat)
                                                 (Etempvar _xUp tfloat)
                                                 tfloat)
                                               (Ebinop Omul
                                                 (Etempvar _yUp tfloat)
                                                 (Etempvar _yUp tfloat)
                                                 tfloat) tfloat)
                                             (Ebinop Omul
                                               (Etempvar _zUp tfloat)
                                               (Etempvar _zUp tfloat) tfloat)
                                             tfloat) :: nil))
                                        (Sset _len
                                          (Ecast
                                            (Ebinop Odiv
                                              (Econst_float (Float.of_bits (Int64.repr 4607182418800017408)) tdouble)
                                              (Etempvar _t'3 tfloat) tdouble)
                                            tfloat)))
                                      (Ssequence
                                        (Sset _xUp
                                          (Ebinop Omul (Etempvar _xUp tfloat)
                                            (Etempvar _len tfloat) tfloat))
                                        (Ssequence
                                          (Sset _yUp
                                            (Ebinop Omul
                                              (Etempvar _yUp tfloat)
                                              (Etempvar _len tfloat) tfloat))
                                          (Ssequence
                                            (Sset _zUp
                                              (Ebinop Omul
                                                (Etempvar _zUp tfloat)
                                                (Etempvar _len tfloat)
                                                tfloat))
                                            (Ssequence
                                              (Ssequence
                                                (Sifthenelse (Ebinop Olt
                                                               (Ebinop Omul
                                                                 (Etempvar _xRight tfloat)
                                                                 (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                                 tdouble)
                                                               (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                               tint)
                                                  (Sset _t'4
                                                    (Ecast
                                                      (Ebinop Omul
                                                        (Etempvar _xRight tfloat)
                                                        (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                        tdouble) tdouble))
                                                  (Sset _t'4
                                                    (Ecast
                                                      (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                      tdouble)))
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Efield
                                                        (Efield
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                  (Tstruct __506 noattr))
                                                                _l
                                                                (tarray (Tunion __484 noattr) 2))
                                                              (Econst_int (Int.repr 0) tint)
                                                              (tptr (Tunion __484 noattr)))
                                                            (Tunion __484 noattr))
                                                          _l
                                                          (Tstruct __478 noattr))
                                                        _dir
                                                        (tarray tschar 3))
                                                      (Econst_int (Int.repr 0) tint)
                                                      (tptr tschar)) tschar)
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Etempvar _t'4 tdouble)
                                                      tint)
                                                    (Econst_int (Int.repr 255) tint)
                                                    tint)))
                                              (Ssequence
                                                (Ssequence
                                                  (Sifthenelse (Ebinop Olt
                                                                 (Ebinop Omul
                                                                   (Etempvar _yRight tfloat)
                                                                   (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                                   tdouble)
                                                                 (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                                 tint)
                                                    (Sset _t'5
                                                      (Ecast
                                                        (Ebinop Omul
                                                          (Etempvar _yRight tfloat)
                                                          (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                          tdouble) tdouble))
                                                    (Sset _t'5
                                                      (Ecast
                                                        (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                        tdouble)))
                                                  (Sassign
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Efield
                                                          (Efield
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                  _l
                                                                  (tarray (Tunion __484 noattr) 2))
                                                                (Econst_int (Int.repr 0) tint)
                                                                (tptr (Tunion __484 noattr)))
                                                              (Tunion __484 noattr))
                                                            _l
                                                            (Tstruct __478 noattr))
                                                          _dir
                                                          (tarray tschar 3))
                                                        (Econst_int (Int.repr 1) tint)
                                                        (tptr tschar))
                                                      tschar)
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Etempvar _t'5 tdouble)
                                                        tint)
                                                      (Econst_int (Int.repr 255) tint)
                                                      tint)))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sifthenelse (Ebinop Olt
                                                                   (Ebinop Omul
                                                                    (Etempvar _zRight tfloat)
                                                                    (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                                    tdouble)
                                                                   (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                                   tint)
                                                      (Sset _t'6
                                                        (Ecast
                                                          (Ebinop Omul
                                                            (Etempvar _zRight tfloat)
                                                            (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                            tdouble) tdouble))
                                                      (Sset _t'6
                                                        (Ecast
                                                          (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                          tdouble)))
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Efield
                                                            (Efield
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                  (Econst_int (Int.repr 0) tint)
                                                                  (tptr (Tunion __484 noattr)))
                                                                (Tunion __484 noattr))
                                                              _l
                                                              (Tstruct __478 noattr))
                                                            _dir
                                                            (tarray tschar 3))
                                                          (Econst_int (Int.repr 2) tint)
                                                          (tptr tschar))
                                                        tschar)
                                                      (Ebinop Oand
                                                        (Ecast
                                                          (Etempvar _t'6 tdouble)
                                                          tint)
                                                        (Econst_int (Int.repr 255) tint)
                                                        tint)))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sifthenelse (Ebinop Olt
                                                                    (Ebinop Omul
                                                                    (Etempvar _xUp tfloat)
                                                                    (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                                    tdouble)
                                                                    (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                                    tint)
                                                        (Sset _t'7
                                                          (Ecast
                                                            (Ebinop Omul
                                                              (Etempvar _xUp tfloat)
                                                              (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                              tdouble)
                                                            tdouble))
                                                        (Sset _t'7
                                                          (Ecast
                                                            (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                            tdouble)))
                                                      (Sassign
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Efield
                                                              (Efield
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                  (Tunion __484 noattr))
                                                                _l
                                                                (Tstruct __478 noattr))
                                                              _dir
                                                              (tarray tschar 3))
                                                            (Econst_int (Int.repr 0) tint)
                                                            (tptr tschar))
                                                          tschar)
                                                        (Ebinop Oand
                                                          (Ecast
                                                            (Etempvar _t'7 tdouble)
                                                            tint)
                                                          (Econst_int (Int.repr 255) tint)
                                                          tint)))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sifthenelse 
                                                          (Ebinop Olt
                                                            (Ebinop Omul
                                                              (Etempvar _yUp tfloat)
                                                              (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                              tdouble)
                                                            (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                            tint)
                                                          (Sset _t'8
                                                            (Ecast
                                                              (Ebinop Omul
                                                                (Etempvar _yUp tfloat)
                                                                (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                                tdouble)
                                                              tdouble))
                                                          (Sset _t'8
                                                            (Ecast
                                                              (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                              tdouble)))
                                                        (Sassign
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Efield
                                                                (Efield
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                  _l
                                                                  (Tstruct __478 noattr))
                                                                _dir
                                                                (tarray tschar 3))
                                                              (Econst_int (Int.repr 1) tint)
                                                              (tptr tschar))
                                                            tschar)
                                                          (Ebinop Oand
                                                            (Ecast
                                                              (Etempvar _t'8 tdouble)
                                                              tint)
                                                            (Econst_int (Int.repr 255) tint)
                                                            tint)))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sifthenelse 
                                                            (Ebinop Olt
                                                              (Ebinop Omul
                                                                (Etempvar _zUp tfloat)
                                                                (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                                tdouble)
                                                              (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                              tint)
                                                            (Sset _t'9
                                                              (Ecast
                                                                (Ebinop Omul
                                                                  (Etempvar _zUp tfloat)
                                                                  (Econst_float (Float.of_bits (Int64.repr 4638707616191610880)) tdouble)
                                                                  tdouble)
                                                                tdouble))
                                                            (Sset _t'9
                                                              (Ecast
                                                                (Econst_float (Float.of_bits (Int64.repr 4638637247447433216)) tdouble)
                                                                tdouble)))
                                                          (Sassign
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Efield
                                                                  (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                  _dir
                                                                  (tarray tschar 3))
                                                                (Econst_int (Int.repr 2) tint)
                                                                (tptr tschar))
                                                              tschar)
                                                            (Ebinop Oand
                                                              (Ecast
                                                                (Etempvar _t'9 tdouble)
                                                                tint)
                                                              (Econst_int (Int.repr 255) tint)
                                                              tint)))
                                                        (Ssequence
                                                          (Sassign
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Efield
                                                                  (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                  _col
                                                                  (tarray tuchar 3))
                                                                (Econst_int (Int.repr 0) tint)
                                                                (tptr tuchar))
                                                              tuchar)
                                                            (Econst_int (Int.repr 0) tint))
                                                          (Ssequence
                                                            (Sassign
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _col
                                                                    (tarray tuchar 3))
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (tptr tuchar))
                                                                tuchar)
                                                              (Econst_int (Int.repr 0) tint))
                                                            (Ssequence
                                                              (Sassign
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _col
                                                                    (tarray tuchar 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tuchar))
                                                                  tuchar)
                                                                (Econst_int (Int.repr 0) tint))
                                                              (Ssequence
                                                                (Sassign
                                                                  (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _pad1
                                                                    tuchar)
                                                                  (Econst_int (Int.repr 0) tint))
                                                                (Ssequence
                                                                  (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _colc
                                                                    (tarray tuchar 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tuchar))
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                  (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _colc
                                                                    (tarray tuchar 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tuchar))
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _colc
                                                                    (tarray tuchar 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tuchar))
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _pad2
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _col
                                                                    (tarray tuchar 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tuchar))
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _col
                                                                    (tarray tuchar 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tuchar))
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 128) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _col
                                                                    (tarray tuchar 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tuchar))
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _pad1
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _colc
                                                                    (tarray tuchar 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tuchar))
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _colc
                                                                    (tarray tuchar 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tuchar))
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 128) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _colc
                                                                    (tarray tuchar 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tuchar))
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _l (tptr (Tstruct __506 noattr)))
                                                                    (Tstruct __506 noattr))
                                                                    _l
                                                                    (tarray (Tunion __484 noattr) 2))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __484 noattr)))
                                                                    (Tunion __484 noattr))
                                                                    _l
                                                                    (Tstruct __478 noattr))
                                                                    _pad2
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Etempvar _xRight tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Etempvar _yRight tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Etempvar _zRight tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Eunop Oneg
                                                                    (Ebinop Oadd
                                                                    (Ebinop Oadd
                                                                    (Ebinop Omul
                                                                    (Etempvar _xEye tfloat)
                                                                    (Etempvar _xRight tfloat)
                                                                    tfloat)
                                                                    (Ebinop Omul
                                                                    (Etempvar _yEye tfloat)
                                                                    (Etempvar _yRight tfloat)
                                                                    tfloat)
                                                                    tfloat)
                                                                    (Ebinop Omul
                                                                    (Etempvar _zEye tfloat)
                                                                    (Etempvar _zRight tfloat)
                                                                    tfloat)
                                                                    tfloat)
                                                                    tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Etempvar _xUp tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Etempvar _yUp tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Etempvar _zUp tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Eunop Oneg
                                                                    (Ebinop Oadd
                                                                    (Ebinop Oadd
                                                                    (Ebinop Omul
                                                                    (Etempvar _xEye tfloat)
                                                                    (Etempvar _xUp tfloat)
                                                                    tfloat)
                                                                    (Ebinop Omul
                                                                    (Etempvar _yEye tfloat)
                                                                    (Etempvar _yUp tfloat)
                                                                    tfloat)
                                                                    tfloat)
                                                                    (Ebinop Omul
                                                                    (Etempvar _zEye tfloat)
                                                                    (Etempvar _zUp tfloat)
                                                                    tfloat)
                                                                    tfloat)
                                                                    tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Etempvar _xLook tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Etempvar _yLook tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Etempvar _zLook tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Eunop Oneg
                                                                    (Ebinop Oadd
                                                                    (Ebinop Oadd
                                                                    (Ebinop Omul
                                                                    (Etempvar _xEye tfloat)
                                                                    (Etempvar _xLook tfloat)
                                                                    tfloat)
                                                                    (Ebinop Omul
                                                                    (Etempvar _yEye tfloat)
                                                                    (Etempvar _yLook tfloat)
                                                                    tfloat)
                                                                    tfloat)
                                                                    (Ebinop Omul
                                                                    (Etempvar _zEye tfloat)
                                                                    (Etempvar _zLook tfloat)
                                                                    tfloat)
                                                                    tfloat)
                                                                    tfloat))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mf (tptr (tarray tfloat 4)))
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    (tptr (tarray tfloat 4)))
                                                                    (tarray tfloat 4))
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    (tptr tfloat))
                                                                    tfloat)
                                                                    (Econst_int (Int.repr 1) tint)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
|}.

Definition f_guLookAtReflect := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_m, (tptr (Tunion __472 noattr))) ::
                (_l, (tptr (Tstruct __506 noattr))) :: (_xEye, tfloat) ::
                (_yEye, tfloat) :: (_zEye, tfloat) :: (_xAt, tfloat) ::
                (_yAt, tfloat) :: (_zAt, tfloat) :: (_xUp, tfloat) ::
                (_yUp, tfloat) :: (_zUp, tfloat) :: nil);
  fn_vars := ((_mf, (tarray (tarray tfloat 4) 4)) :: nil);
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Scall None
    (Evar _guLookAtReflectF (Tfunction
                              ((tptr (tarray tfloat 4)) ::
                               (tptr (Tstruct __506 noattr)) :: tfloat ::
                               tfloat :: tfloat :: tfloat :: tfloat ::
                               tfloat :: tfloat :: tfloat :: tfloat :: nil)
                              tvoid cc_default))
    ((Evar _mf (tarray (tarray tfloat 4) 4)) ::
     (Etempvar _l (tptr (Tstruct __506 noattr))) ::
     (Etempvar _xEye tfloat) :: (Etempvar _yEye tfloat) ::
     (Etempvar _zEye tfloat) :: (Etempvar _xAt tfloat) ::
     (Etempvar _yAt tfloat) :: (Etempvar _zAt tfloat) ::
     (Etempvar _xUp tfloat) :: (Etempvar _yUp tfloat) ::
     (Etempvar _zUp tfloat) :: nil))
  (Scall None
    (Evar _guMtxF2L (Tfunction
                      ((tptr (tarray tfloat 4)) ::
                       (tptr (Tunion __472 noattr)) :: nil) tvoid cc_default))
    ((Evar _mf (tarray (tarray tfloat 4) 4)) ::
     (Etempvar _m (tptr (Tunion __472 noattr))) :: nil)))
|}.

Definition composites : list composite_definition :=
(Composite __472 Union
   (Member_plain _m (tarray (tarray tint 4) 4) ::
    Member_plain _force_structure_alignment tlong :: nil)
   noattr ::
 Composite __478 Struct
   (Member_plain _col (tarray tuchar 3) :: Member_plain _pad1 tuchar ::
    Member_plain _colc (tarray tuchar 3) :: Member_plain _pad2 tuchar ::
    Member_plain _dir (tarray tschar 3) :: Member_plain _pad3 tuchar :: nil)
   noattr ::
 Composite __484 Union
   (Member_plain _l (Tstruct __478 noattr) ::
    Member_plain _force_structure_alignment (tarray tlong 2) :: nil)
   noattr ::
 Composite __506 Struct
   (Member_plain _l (tarray (Tunion __484 noattr) 2) :: nil)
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
 (_sqrtf,
   Gfun(External (EF_external "sqrtf"
                   (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
     (tfloat :: nil) tfloat cc_default)) ::
 (_guMtxF2L,
   Gfun(External (EF_external "guMtxF2L"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default))
     ((tptr (tarray tfloat 4)) :: (tptr (Tunion __472 noattr)) :: nil) tvoid
     cc_default)) ::
 (_guMtxIdentF,
   Gfun(External (EF_external "guMtxIdentF"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr (tarray tfloat 4)) :: nil) tvoid cc_default)) ::
 (_guLookAtReflectF, Gfun(Internal f_guLookAtReflectF)) ::
 (_guLookAtReflect, Gfun(Internal f_guLookAtReflect)) :: nil).

Definition public_idents : list ident :=
(_guLookAtReflect :: _guLookAtReflectF :: _guMtxIdentF :: _guMtxF2L ::
 _sqrtf :: ___builtin_debug :: ___builtin_sync_fetch_and_add ::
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


