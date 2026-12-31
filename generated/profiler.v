(* ======================================================================
   GENERATED FILE -- DO NOT EDIT.
   Produced by: pipeline/clightgen.sh
   From source: vendor/sm64/src/game/profiler.c
   clightgen:   The CompCert CompCert AST generator, version 3.15
   Flags:       -normalize -nostdinc -fstruct-passing -Ivendor/sm64/include -Ivendor/sm64/build/us -Ivendor/sm64/build/us/include -Ivendor/sm64/src -Ivendor/sm64 -Ivendor/sm64/include/libc -DVERSION_US=1 -DF3DEX_GBI_2=1 -DF3DEX_GBI_SHARED=1 -D_FINALROM=1 -DTARGET_N64=1 -DNON_MATCHING=1 -DAVOID_UB=1 -D_LANGUAGE_C=1 -include pipeline/proof_n64.h (+ __stringlit_ -> __stringlit_profiler_)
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
  Definition source_file := "vendor/sm64/src/game/profiler.c".
  Definition normalized := true.
End Info.

Definition _Controller : ident := $"Controller".
Definition _ProfilerFrameData : ident := $"ProfilerFrameData".
Definition __292 : ident := $"_anon_492449ad5917".
Definition __333 : ident := $"_anon_b68c7cd607b8".
Definition __335 : ident := $"_anon_cc23475d879a".
Definition __337 : ident := $"_anon_582ea1ea7a16".
Definition __339 : ident := $"_anon_1f056269c846".
Definition __341 : ident := $"_anon_e728cafb3139_0".
Definition __343 : ident := $"_anon_e728cafb3139_1".
Definition __345 : ident := $"_anon_082533b0d3da".
Definition __347 : ident := $"_anon_326d1d817e71".
Definition __349 : ident := $"_anon_93f6c6d42751".
Definition __351 : ident := $"_anon_7fe8a69a4b23".
Definition __353 : ident := $"_anon_4f0efebcc12b".
Definition __355 : ident := $"_anon_aa3f148f9bf1".
Definition __357 : ident := $"_anon_336f2d3e0b53".
Definition __359 : ident := $"_anon_5b5ce0cbc558".
Definition __361 : ident := $"_anon_f17a035c1639".
Definition __370 : ident := $"_anon_50f496f0a47e".
Definition __372 : ident := $"_anon_56e646c222b2".
Definition __409 : ident := $"_anon_ae165a813d32".
Definition __411 : ident := $"_anon_e4bae3b10b78".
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
Definition __g : ident := $"_g".
Definition __g__1 : ident := $"_g__1".
Definition __g__10 : ident := $"_g__10".
Definition __g__11 : ident := $"_g__11".
Definition __g__2 : ident := $"_g__2".
Definition __g__3 : ident := $"_g__3".
Definition __g__4 : ident := $"_g__4".
Definition __g__5 : ident := $"_g__5".
Definition __g__6 : ident := $"_g__6".
Definition __g__7 : ident := $"_g__7".
Definition __g__8 : ident := $"_g__8".
Definition __g__9 : ident := $"_g__9".
Definition _addr : ident := $"addr".
Definition _base : ident := $"base".
Definition _button : ident := $"button".
Definition _buttonDown : ident := $"buttonDown".
Definition _buttonPressed : ident := $"buttonPressed".
Definition _clockBase : ident := $"clockBase".
Definition _clockEnd : ident := $"clockEnd".
Definition _clockStart : ident := $"clockStart".
Definition _cmd : ident := $"cmd".
Definition _color : ident := $"color".
Definition _controllerData : ident := $"controllerData".
Definition _cs : ident := $"cs".
Definition _ct : ident := $"ct".
Definition _data : ident := $"data".
Definition _dma : ident := $"dma".
Definition _dram : ident := $"dram".
Definition _draw_profiler : ident := $"draw_profiler".
Definition _draw_profiler_bar : ident := $"draw_profiler_bar".
Definition _draw_profiler_mode_0 : ident := $"draw_profiler_mode_0".
Definition _draw_profiler_mode_1 : ident := $"draw_profiler_mode_1".
Definition _draw_reference_profiler_bars : ident := $"draw_reference_profiler_bars".
Definition _durationEnd : ident := $"durationEnd".
Definition _durationStart : ident := $"durationStart".
Definition _errnum : ident := $"errnum".
Definition _eventID : ident := $"eventID".
Definition _fillrect : ident := $"fillrect".
Definition _flag : ident := $"flag".
Definition _fmt : ident := $"fmt".
Definition _force_structure_alignment : ident := $"force_structure_alignment".
Definition _gCurrentFrameIndex1 : ident := $"gCurrentFrameIndex1".
Definition _gCurrentFrameIndex2 : ident := $"gCurrentFrameIndex2".
Definition _gDisplayListHead : ident := $"gDisplayListHead".
Definition _gPlayer1Controller : ident := $"gPlayer1Controller".
Definition _gProfilerFrameData : ident := $"gProfilerFrameData".
Definition _gProfilerMode : ident := $"gProfilerMode".
Definition _gameTimes : ident := $"gameTimes".
Definition _gfxTimes : ident := $"gfxTimes".
Definition _i : ident := $"i".
Definition _len : ident := $"len".
Definition _levelScriptDuration : ident := $"levelScriptDuration".
Definition _line : ident := $"line".
Definition _loadtile : ident := $"loadtile".
Definition _loadtlut : ident := $"loadtlut".
Definition _lodscale : ident := $"lodscale".
Definition _main : ident := $"main".
Definition _masks : ident := $"masks".
Definition _maskt : ident := $"maskt".
Definition _ms : ident := $"ms".
Definition _mt : ident := $"mt".
Definition _muxs0 : ident := $"muxs0".
Definition _muxs1 : ident := $"muxs1".
Definition _mw_index : ident := $"mw_index".
Definition _numSoundTimes : ident := $"numSoundTimes".
Definition _numVblankTimes : ident := $"numVblankTimes".
Definition _number : ident := $"number".
Definition _on : ident := $"on".
Definition _osClockRate : ident := $"osClockRate".
Definition _osGetTime : ident := $"osGetTime".
Definition _pad : ident := $"pad".
Definition _pad0 : ident := $"pad0".
Definition _pad1 : ident := $"pad1".
Definition _pad2 : ident := $"pad2".
Definition _palette : ident := $"palette".
Definition _par : ident := $"par".
Definition _param : ident := $"param".
Definition _perspnorm : ident := $"perspnorm".
Definition _popmtx : ident := $"popmtx".
Definition _posY : ident := $"posY".
Definition _prim_level : ident := $"prim_level".
Definition _prim_min_level : ident := $"prim_min_level".
Definition _profiler : ident := $"profiler".
Definition _profiler_log_gfx_time : ident := $"profiler_log_gfx_time".
Definition _profiler_log_thread4_time : ident := $"profiler_log_thread4_time".
Definition _profiler_log_thread5_time : ident := $"profiler_log_thread5_time".
Definition _profiler_log_vblank_time : ident := $"profiler_log_vblank_time".
Definition _rawStickX : ident := $"rawStickX".
Definition _rawStickY : ident := $"rawStickY".
Definition _rdpDuration : ident := $"rdpDuration".
Definition _rectX1 : ident := $"rectX1".
Definition _rectX2 : ident := $"rectX2".
Definition _renderDuration : ident := $"renderDuration".
Definition _rspDuration : ident := $"rspDuration".
Definition _s : ident := $"s".
Definition _scale : ident := $"scale".
Definition _segment : ident := $"segment".
Definition _setcolor : ident := $"setcolor".
Definition _setcombine : ident := $"setcombine".
Definition _setimg : ident := $"setimg".
Definition _setothermodeH : ident := $"setothermodeH".
Definition _setothermodeL : ident := $"setothermodeL".
Definition _settile : ident := $"settile".
Definition _settilesize : ident := $"settilesize".
Definition _sft : ident := $"sft".
Definition _sh : ident := $"sh".
Definition _shifts : ident := $"shifts".
Definition _shiftt : ident := $"shiftt".
Definition _siz : ident := $"siz".
Definition _sl : ident := $"sl".
Definition _soundDuration : ident := $"soundDuration".
Definition _soundTimes : ident := $"soundTimes".
Definition _status : ident := $"status".
Definition _statusData : ident := $"statusData".
Definition _stickMag : ident := $"stickMag".
Definition _stickX : ident := $"stickX".
Definition _stickY : ident := $"stickY".
Definition _stick_x : ident := $"stick_x".
Definition _stick_y : ident := $"stick_y".
Definition _t : ident := $"t".
Definition _taskStart : ident := $"taskStart".
Definition _texture : ident := $"texture".
Definition _th : ident := $"th".
Definition _tile : ident := $"tile".
Definition _tl : ident := $"tl".
Definition _tmem : ident := $"tmem".
Definition _tri : ident := $"tri".
Definition _type : ident := $"type".
Definition _v : ident := $"v".
Definition _vblank : ident := $"vblank".
Definition _vblankTimes : ident := $"vblankTimes".
Definition _w0 : ident := $"w0".
Definition _w1 : ident := $"w1".
Definition _wd : ident := $"wd".
Definition _words : ident := $"words".
Definition _x0 : ident := $"x0".
Definition _x0frac : ident := $"x0frac".
Definition _x1 : ident := $"x1".
Definition _x1frac : ident := $"x1frac".
Definition _y0 : ident := $"y0".
Definition _y0frac : ident := $"y0frac".
Definition _y1 : ident := $"y1".
Definition _y1frac : ident := $"y1frac".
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
Definition _t'20 : ident := 147%positive.
Definition _t'21 : ident := 148%positive.
Definition _t'22 : ident := 149%positive.
Definition _t'23 : ident := 150%positive.
Definition _t'24 : ident := 151%positive.
Definition _t'25 : ident := 152%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition v_osClockRate := {|
  gvar_info := tulong;
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gDisplayListHead := {|
  gvar_info := (tptr (Tunion __372 noattr));
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gPlayer1Controller := {|
  gvar_info := (tptr (Tstruct _Controller noattr));
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gProfilerMode := {|
  gvar_info := tshort;
  gvar_init := (Init_int16 (Int.repr 0) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gCurrentFrameIndex1 := {|
  gvar_info := tshort;
  gvar_init := (Init_int16 (Int.repr 1) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gCurrentFrameIndex2 := {|
  gvar_info := tshort;
  gvar_init := (Init_int16 (Int.repr 0) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gProfilerFrameData := {|
  gvar_info := (tarray (Tstruct _ProfilerFrameData noattr) 2);
  gvar_init := (Init_space 400 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition f_profiler_log_thread5_time := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_eventID, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: (_t'4, tshort) :: (_t'3, tshort) ::
               (_t'2, tshort) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1) (Evar _osGetTime (Tfunction nil tulong cc_default))
      nil)
    (Ssequence
      (Sset _t'4 (Evar _gCurrentFrameIndex1 tshort))
      (Sassign
        (Ederef
          (Ebinop Oadd
            (Efield
              (Ederef
                (Ebinop Oadd
                  (Evar _gProfilerFrameData (tarray (Tstruct _ProfilerFrameData noattr) 2))
                  (Etempvar _t'4 tshort)
                  (tptr (Tstruct _ProfilerFrameData noattr)))
                (Tstruct _ProfilerFrameData noattr)) _gameTimes
              (tarray tulong 5)) (Etempvar _eventID tint) (tptr tulong))
          tulong) (Etempvar _t'1 tulong))))
  (Sifthenelse (Ebinop Oeq (Etempvar _eventID tint)
                 (Econst_int (Int.repr 4) tint) tint)
    (Ssequence
      (Ssequence
        (Sset _t'3 (Evar _gCurrentFrameIndex1 tshort))
        (Sassign (Evar _gCurrentFrameIndex1 tshort)
          (Ebinop Oxor (Etempvar _t'3 tshort) (Econst_int (Int.repr 1) tint)
            tint)))
      (Ssequence
        (Sset _t'2 (Evar _gCurrentFrameIndex1 tshort))
        (Sassign
          (Efield
            (Ederef
              (Ebinop Oadd
                (Evar _gProfilerFrameData (tarray (Tstruct _ProfilerFrameData noattr) 2))
                (Etempvar _t'2 tshort)
                (tptr (Tstruct _ProfilerFrameData noattr)))
              (Tstruct _ProfilerFrameData noattr)) _numSoundTimes tshort)
          (Econst_int (Int.repr 0) tint))))
    Sskip))
|}.

Definition f_profiler_log_thread4_time := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((_profiler, (tptr (Tstruct _ProfilerFrameData noattr))) ::
               (_t'2, tulong) :: (_t'1, tshort) :: (_t'4, tshort) ::
               (_t'3, tshort) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'4 (Evar _gCurrentFrameIndex1 tshort))
    (Sset _profiler
      (Ebinop Oadd
        (Evar _gProfilerFrameData (tarray (Tstruct _ProfilerFrameData noattr) 2))
        (Etempvar _t'4 tshort) (tptr (Tstruct _ProfilerFrameData noattr)))))
  (Ssequence
    (Sset _t'3
      (Efield
        (Ederef
          (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
          (Tstruct _ProfilerFrameData noattr)) _numSoundTimes tshort))
    (Sifthenelse (Ebinop Olt (Etempvar _t'3 tshort)
                   (Ecast
                     (Ebinop Odiv (Esizeof (tarray tulong 8) tuint)
                       (Esizeof tulong tuint) tuint) tint) tint)
      (Ssequence
        (Ssequence
          (Ssequence
            (Sset _t'1
              (Efield
                (Ederef
                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                  (Tstruct _ProfilerFrameData noattr)) _numSoundTimes tshort))
            (Sassign
              (Efield
                (Ederef
                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                  (Tstruct _ProfilerFrameData noattr)) _numSoundTimes tshort)
              (Ebinop Oadd (Etempvar _t'1 tshort)
                (Econst_int (Int.repr 1) tint) tint)))
          (Scall (Some _t'2)
            (Evar _osGetTime (Tfunction nil tulong cc_default)) nil))
        (Sassign
          (Ederef
            (Ebinop Oadd
              (Efield
                (Ederef
                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                  (Tstruct _ProfilerFrameData noattr)) _soundTimes
                (tarray tulong 8)) (Etempvar _t'1 tshort) (tptr tulong))
            tulong) (Etempvar _t'2 tulong)))
      Sskip)))
|}.

Definition f_profiler_log_gfx_time := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_eventID, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: (_t'4, tshort) :: (_t'3, tshort) ::
               (_t'2, tshort) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _eventID tint)
                 (Econst_int (Int.repr 0) tint) tint)
    (Ssequence
      (Ssequence
        (Sset _t'4 (Evar _gCurrentFrameIndex2 tshort))
        (Sassign (Evar _gCurrentFrameIndex2 tshort)
          (Ebinop Oxor (Etempvar _t'4 tshort) (Econst_int (Int.repr 1) tint)
            tint)))
      (Ssequence
        (Sset _t'3 (Evar _gCurrentFrameIndex2 tshort))
        (Sassign
          (Efield
            (Ederef
              (Ebinop Oadd
                (Evar _gProfilerFrameData (tarray (Tstruct _ProfilerFrameData noattr) 2))
                (Etempvar _t'3 tshort)
                (tptr (Tstruct _ProfilerFrameData noattr)))
              (Tstruct _ProfilerFrameData noattr)) _numVblankTimes tshort)
          (Econst_int (Int.repr 0) tint))))
    Sskip)
  (Ssequence
    (Scall (Some _t'1) (Evar _osGetTime (Tfunction nil tulong cc_default))
      nil)
    (Ssequence
      (Sset _t'2 (Evar _gCurrentFrameIndex2 tshort))
      (Sassign
        (Ederef
          (Ebinop Oadd
            (Efield
              (Ederef
                (Ebinop Oadd
                  (Evar _gProfilerFrameData (tarray (Tstruct _ProfilerFrameData noattr) 2))
                  (Etempvar _t'2 tshort)
                  (tptr (Tstruct _ProfilerFrameData noattr)))
                (Tstruct _ProfilerFrameData noattr)) _gfxTimes
              (tarray tulong 3)) (Etempvar _eventID tint) (tptr tulong))
          tulong) (Etempvar _t'1 tulong)))))
|}.

Definition f_profiler_log_vblank_time := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((_profiler, (tptr (Tstruct _ProfilerFrameData noattr))) ::
               (_t'2, tulong) :: (_t'1, tshort) :: (_t'4, tshort) ::
               (_t'3, tshort) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'4 (Evar _gCurrentFrameIndex2 tshort))
    (Sset _profiler
      (Ebinop Oadd
        (Evar _gProfilerFrameData (tarray (Tstruct _ProfilerFrameData noattr) 2))
        (Etempvar _t'4 tshort) (tptr (Tstruct _ProfilerFrameData noattr)))))
  (Ssequence
    (Sset _t'3
      (Efield
        (Ederef
          (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
          (Tstruct _ProfilerFrameData noattr)) _numVblankTimes tshort))
    (Sifthenelse (Ebinop Olt (Etempvar _t'3 tshort)
                   (Ecast
                     (Ebinop Odiv (Esizeof (tarray tulong 8) tuint)
                       (Esizeof tulong tuint) tuint) tint) tint)
      (Ssequence
        (Ssequence
          (Ssequence
            (Sset _t'1
              (Efield
                (Ederef
                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                  (Tstruct _ProfilerFrameData noattr)) _numVblankTimes
                tshort))
            (Sassign
              (Efield
                (Ederef
                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                  (Tstruct _ProfilerFrameData noattr)) _numVblankTimes
                tshort)
              (Ebinop Oadd (Etempvar _t'1 tshort)
                (Econst_int (Int.repr 1) tint) tint)))
          (Scall (Some _t'2)
            (Evar _osGetTime (Tfunction nil tulong cc_default)) nil))
        (Sassign
          (Ederef
            (Ebinop Oadd
              (Efield
                (Ederef
                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                  (Tstruct _ProfilerFrameData noattr)) _vblankTimes
                (tarray tulong 8)) (Etempvar _t'1 tshort) (tptr tulong))
            tulong) (Etempvar _t'2 tulong)))
      Sskip)))
|}.

Definition f_draw_profiler_bar := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_clockBase, tulong) :: (_clockStart, tulong) ::
                (_clockEnd, tulong) :: (_posY, tshort) ::
                (_color, tushort) :: nil);
  fn_vars := nil;
  fn_temps := ((_durationStart, tlong) :: (_durationEnd, tlong) ::
               (_rectX1, tint) :: (_rectX2, tint) ::
               (__g, (tptr (Tunion __372 noattr))) ::
               (__g__1, (tptr (Tunion __372 noattr))) ::
               (__g__2, (tptr (Tunion __372 noattr))) ::
               (_t'5, (tptr (Tunion __372 noattr))) ::
               (_t'4, (tptr (Tunion __372 noattr))) ::
               (_t'3, (tptr (Tunion __372 noattr))) :: (_t'2, tlong) ::
               (_t'1, tlong) :: (_t'7, tulong) :: (_t'6, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Ssequence
      (Sset _t'1
        (Ecast
          (Ebinop Osub (Etempvar _clockStart tulong)
            (Etempvar _clockBase tulong) tulong) tlong))
      (Sset _durationStart (Etempvar _t'1 tlong)))
    (Sifthenelse (Ebinop Olt (Etempvar _t'1 tlong)
                   (Econst_int (Int.repr 0) tint) tint)
      (Sset _durationStart (Ecast (Econst_int (Int.repr 0) tint) tlong))
      Sskip))
  (Ssequence
    (Ssequence
      (Ssequence
        (Sset _t'2
          (Ecast
            (Ebinop Osub (Etempvar _clockEnd tulong)
              (Etempvar _clockBase tulong) tulong) tlong))
        (Sset _durationEnd (Etempvar _t'2 tlong)))
      (Sifthenelse (Ebinop Olt (Etempvar _t'2 tlong)
                     (Econst_int (Int.repr 0) tint) tint)
        (Sset _durationEnd (Ecast (Econst_int (Int.repr 0) tint) tlong))
        Sskip))
    (Ssequence
      (Ssequence
        (Sset _t'7 (Evar _osClockRate tulong))
        (Sset _rectX1
          (Ecast
            (Ebinop Oadd
              (Ebinop Odiv
                (Ebinop Omul
                  (Ebinop Odiv
                    (Ebinop Omul (Etempvar _durationStart tlong)
                      (Econst_int (Int.repr 1000000) tint) tlong)
                    (Etempvar _t'7 tulong) tulong)
                  (Econst_int (Int.repr 3) tint) tulong)
                (Econst_int (Int.repr 1000) tint) tulong)
              (Econst_int (Int.repr 30) tint) tulong) tint)))
      (Ssequence
        (Ssequence
          (Sset _t'6 (Evar _osClockRate tulong))
          (Sset _rectX2
            (Ecast
              (Ebinop Oadd
                (Ebinop Odiv
                  (Ebinop Omul
                    (Ebinop Odiv
                      (Ebinop Omul (Etempvar _durationEnd tlong)
                        (Econst_int (Int.repr 1000000) tint) tlong)
                      (Etempvar _t'6 tulong) tulong)
                    (Econst_int (Int.repr 3) tint) tulong)
                  (Econst_int (Int.repr 1000) tint) tulong)
                (Econst_int (Int.repr 30) tint) tulong) tint)))
        (Ssequence
          (Sifthenelse (Ebinop Ogt (Etempvar _rectX1 tint)
                         (Econst_int (Int.repr 319) tint) tint)
            (Sset _clockStart
              (Ecast (Econst_int (Int.repr 319) tint) tulong))
            Sskip)
          (Ssequence
            (Sifthenelse (Ebinop Ogt (Etempvar _rectX2 tint)
                           (Econst_int (Int.repr 319) tint) tint)
              (Sset _clockEnd
                (Ecast (Econst_int (Int.repr 319) tint) tulong))
              Sskip)
            (Sifthenelse (Ebinop Olt (Etempvar _rectX1 tint)
                           (Etempvar _rectX2 tint) tint)
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'3
                        (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
                      (Sassign
                        (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                        (Ebinop Oadd
                          (Etempvar _t'3 (tptr (Tunion __372 noattr)))
                          (Econst_int (Int.repr 1) tint)
                          (tptr (Tunion __372 noattr)))))
                    (Sset __g
                      (Ecast (Etempvar _t'3 (tptr (Tunion __372 noattr)))
                        (tptr (Tunion __372 noattr)))))
                  (Ssequence
                    (Sassign
                      (Efield
                        (Efield
                          (Ederef (Etempvar __g (tptr (Tunion __372 noattr)))
                            (Tunion __372 noattr)) _words
                          (Tstruct __370 noattr)) _w0 tuint)
                      (Ecast
                        (Ebinop Oshl
                          (Ebinop Oand
                            (Ecast (Econst_int (Int.repr 231) tint) tuint)
                            (Ebinop Osub
                              (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                (Econst_int (Int.repr 8) tint) tint)
                              (Econst_int (Int.repr 1) tint) tint) tuint)
                          (Econst_int (Int.repr 24) tint) tuint) tuint))
                    (Sassign
                      (Efield
                        (Efield
                          (Ederef (Etempvar __g (tptr (Tunion __372 noattr)))
                            (Tunion __372 noattr)) _words
                          (Tstruct __370 noattr)) _w1 tuint)
                      (Econst_int (Int.repr 0) tint))))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Sset _t'4
                          (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
                        (Sassign
                          (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                          (Ebinop Oadd
                            (Etempvar _t'4 (tptr (Tunion __372 noattr)))
                            (Econst_int (Int.repr 1) tint)
                            (tptr (Tunion __372 noattr)))))
                      (Sset __g__1
                        (Ecast (Etempvar _t'4 (tptr (Tunion __372 noattr)))
                          (tptr (Tunion __372 noattr)))))
                    (Ssequence
                      (Sassign
                        (Efield
                          (Efield
                            (Ederef
                              (Etempvar __g__1 (tptr (Tunion __372 noattr)))
                              (Tunion __372 noattr)) _words
                            (Tstruct __370 noattr)) _w0 tuint)
                        (Ecast
                          (Ebinop Oshl
                            (Ebinop Oand
                              (Ecast (Econst_int (Int.repr 247) tint) tuint)
                              (Ebinop Osub
                                (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                  (Econst_int (Int.repr 8) tint) tint)
                                (Econst_int (Int.repr 1) tint) tint) tuint)
                            (Econst_int (Int.repr 24) tint) tuint) tuint))
                      (Sassign
                        (Efield
                          (Efield
                            (Ederef
                              (Etempvar __g__1 (tptr (Tunion __372 noattr)))
                              (Tunion __372 noattr)) _words
                            (Tstruct __370 noattr)) _w1 tuint)
                        (Ecast
                          (Ebinop Oor
                            (Ebinop Oshl (Etempvar _color tushort)
                              (Econst_int (Int.repr 16) tint) tint)
                            (Etempvar _color tushort) tint) tuint))))
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Sset _t'5
                          (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
                        (Sassign
                          (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                          (Ebinop Oadd
                            (Etempvar _t'5 (tptr (Tunion __372 noattr)))
                            (Econst_int (Int.repr 1) tint)
                            (tptr (Tunion __372 noattr)))))
                      (Sset __g__2
                        (Ecast (Etempvar _t'5 (tptr (Tunion __372 noattr)))
                          (tptr (Tunion __372 noattr)))))
                    (Ssequence
                      (Sassign
                        (Efield
                          (Efield
                            (Ederef
                              (Etempvar __g__2 (tptr (Tunion __372 noattr)))
                              (Tunion __372 noattr)) _words
                            (Tstruct __370 noattr)) _w0 tuint)
                        (Ebinop Oor
                          (Ebinop Oor
                            (Ecast
                              (Ebinop Oshl
                                (Ebinop Oand
                                  (Ecast (Econst_int (Int.repr 246) tint)
                                    tuint)
                                  (Ebinop Osub
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 8) tint) tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  tuint) (Econst_int (Int.repr 24) tint)
                                tuint) tuint)
                            (Ecast
                              (Ebinop Oshl
                                (Ebinop Oand
                                  (Ecast (Etempvar _rectX2 tint) tuint)
                                  (Ebinop Osub
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 10) tint) tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  tuint) (Econst_int (Int.repr 14) tint)
                                tuint) tuint) tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast
                                  (Ebinop Oadd (Etempvar _posY tshort)
                                    (Econst_int (Int.repr 2) tint) tint)
                                  tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 10) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 2) tint) tuint) tuint)
                          tuint))
                      (Sassign
                        (Efield
                          (Efield
                            (Ederef
                              (Etempvar __g__2 (tptr (Tunion __372 noattr)))
                              (Tunion __372 noattr)) _words
                            (Tstruct __370 noattr)) _w1 tuint)
                        (Ebinop Oor
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Etempvar _rectX1 tint) tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 10) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 14) tint) tuint) tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Etempvar _posY tshort) tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 10) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 2) tint) tuint) tuint)
                          tuint))))))
              Sskip)))))))
|}.

Definition f_draw_reference_profiler_bars := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((__g, (tptr (Tunion __372 noattr))) ::
               (__g__1, (tptr (Tunion __372 noattr))) ::
               (__g__2, (tptr (Tunion __372 noattr))) ::
               (__g__3, (tptr (Tunion __372 noattr))) ::
               (__g__4, (tptr (Tunion __372 noattr))) ::
               (__g__5, (tptr (Tunion __372 noattr))) ::
               (__g__6, (tptr (Tunion __372 noattr))) ::
               (__g__7, (tptr (Tunion __372 noattr))) ::
               (__g__8, (tptr (Tunion __372 noattr))) ::
               (__g__9, (tptr (Tunion __372 noattr))) ::
               (__g__10, (tptr (Tunion __372 noattr))) ::
               (__g__11, (tptr (Tunion __372 noattr))) ::
               (_t'12, (tptr (Tunion __372 noattr))) ::
               (_t'11, (tptr (Tunion __372 noattr))) ::
               (_t'10, (tptr (Tunion __372 noattr))) ::
               (_t'9, (tptr (Tunion __372 noattr))) ::
               (_t'8, (tptr (Tunion __372 noattr))) ::
               (_t'7, (tptr (Tunion __372 noattr))) ::
               (_t'6, (tptr (Tunion __372 noattr))) ::
               (_t'5, (tptr (Tunion __372 noattr))) ::
               (_t'4, (tptr (Tunion __372 noattr))) ::
               (_t'3, (tptr (Tunion __372 noattr))) ::
               (_t'2, (tptr (Tunion __372 noattr))) ::
               (_t'1, (tptr (Tunion __372 noattr))) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Ssequence
      (Ssequence
        (Sset _t'1 (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
        (Sassign (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
          (Ebinop Oadd (Etempvar _t'1 (tptr (Tunion __372 noattr)))
            (Econst_int (Int.repr 1) tint) (tptr (Tunion __372 noattr)))))
      (Sset __g
        (Ecast (Etempvar _t'1 (tptr (Tunion __372 noattr)))
          (tptr (Tunion __372 noattr)))))
    (Ssequence
      (Sassign
        (Efield
          (Efield
            (Ederef (Etempvar __g (tptr (Tunion __372 noattr)))
              (Tunion __372 noattr)) _words (Tstruct __370 noattr)) _w0
          tuint)
        (Ecast
          (Ebinop Oshl
            (Ebinop Oand (Ecast (Econst_int (Int.repr 231) tint) tuint)
              (Ebinop Osub
                (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                  (Econst_int (Int.repr 8) tint) tint)
                (Econst_int (Int.repr 1) tint) tint) tuint)
            (Econst_int (Int.repr 24) tint) tuint) tuint))
      (Sassign
        (Efield
          (Efield
            (Ederef (Etempvar __g (tptr (Tunion __372 noattr)))
              (Tunion __372 noattr)) _words (Tstruct __370 noattr)) _w1
          tuint) (Econst_int (Int.repr 0) tint))))
  (Ssequence
    (Ssequence
      (Ssequence
        (Ssequence
          (Sset _t'2 (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
          (Sassign (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
            (Ebinop Oadd (Etempvar _t'2 (tptr (Tunion __372 noattr)))
              (Econst_int (Int.repr 1) tint) (tptr (Tunion __372 noattr)))))
        (Sset __g__1
          (Ecast (Etempvar _t'2 (tptr (Tunion __372 noattr)))
            (tptr (Tunion __372 noattr)))))
      (Ssequence
        (Sassign
          (Efield
            (Efield
              (Ederef (Etempvar __g__1 (tptr (Tunion __372 noattr)))
                (Tunion __372 noattr)) _words (Tstruct __370 noattr)) _w0
            tuint)
          (Ecast
            (Ebinop Oshl
              (Ebinop Oand (Ecast (Econst_int (Int.repr 247) tint) tuint)
                (Ebinop Osub
                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                    (Econst_int (Int.repr 8) tint) tint)
                  (Econst_int (Int.repr 1) tint) tint) tuint)
              (Econst_int (Int.repr 24) tint) tuint) tuint))
        (Sassign
          (Efield
            (Efield
              (Ederef (Etempvar __g__1 (tptr (Tunion __372 noattr)))
                (Tunion __372 noattr)) _words (Tstruct __370 noattr)) _w1
            tuint)
          (Ecast
            (Ebinop Oor
              (Ebinop Oshl
                (Ebinop Oor
                  (Ebinop Oor
                    (Ebinop Oor
                      (Ebinop Oand
                        (Ebinop Oshl (Econst_int (Int.repr 40) tint)
                          (Econst_int (Int.repr 8) tint) tint)
                        (Econst_int (Int.repr 63488) tint) tint)
                      (Ebinop Oand
                        (Ebinop Oshl (Econst_int (Int.repr 80) tint)
                          (Econst_int (Int.repr 3) tint) tint)
                        (Econst_int (Int.repr 1984) tint) tint) tint)
                    (Ebinop Oand
                      (Ebinop Oshr (Econst_int (Int.repr 255) tint)
                        (Econst_int (Int.repr 2) tint) tint)
                      (Econst_int (Int.repr 62) tint) tint) tint)
                  (Ebinop Oand (Econst_int (Int.repr 1) tint)
                    (Econst_int (Int.repr 1) tint) tint) tint)
                (Econst_int (Int.repr 16) tint) tint)
              (Ebinop Oor
                (Ebinop Oor
                  (Ebinop Oor
                    (Ebinop Oand
                      (Ebinop Oshl (Econst_int (Int.repr 40) tint)
                        (Econst_int (Int.repr 8) tint) tint)
                      (Econst_int (Int.repr 63488) tint) tint)
                    (Ebinop Oand
                      (Ebinop Oshl (Econst_int (Int.repr 80) tint)
                        (Econst_int (Int.repr 3) tint) tint)
                      (Econst_int (Int.repr 1984) tint) tint) tint)
                  (Ebinop Oand
                    (Ebinop Oshr (Econst_int (Int.repr 255) tint)
                      (Econst_int (Int.repr 2) tint) tint)
                    (Econst_int (Int.repr 62) tint) tint) tint)
                (Ebinop Oand (Econst_int (Int.repr 1) tint)
                  (Econst_int (Int.repr 1) tint) tint) tint) tint) tuint))))
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence
            (Sset _t'3 (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
            (Sassign (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
              (Ebinop Oadd (Etempvar _t'3 (tptr (Tunion __372 noattr)))
                (Econst_int (Int.repr 1) tint) (tptr (Tunion __372 noattr)))))
          (Sset __g__2
            (Ecast (Etempvar _t'3 (tptr (Tunion __372 noattr)))
              (tptr (Tunion __372 noattr)))))
        (Ssequence
          (Sassign
            (Efield
              (Efield
                (Ederef (Etempvar __g__2 (tptr (Tunion __372 noattr)))
                  (Tunion __372 noattr)) _words (Tstruct __370 noattr)) _w0
              tuint)
            (Ebinop Oor
              (Ebinop Oor
                (Ecast
                  (Ebinop Oshl
                    (Ebinop Oand
                      (Ecast (Econst_int (Int.repr 246) tint) tuint)
                      (Ebinop Osub
                        (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                          (Econst_int (Int.repr 8) tint) tint)
                        (Econst_int (Int.repr 1) tint) tint) tuint)
                    (Econst_int (Int.repr 24) tint) tuint) tuint)
                (Ecast
                  (Ebinop Oshl
                    (Ebinop Oand
                      (Ecast (Econst_int (Int.repr 79) tint) tuint)
                      (Ebinop Osub
                        (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                          (Econst_int (Int.repr 10) tint) tint)
                        (Econst_int (Int.repr 1) tint) tint) tuint)
                    (Econst_int (Int.repr 14) tint) tuint) tuint) tuint)
              (Ecast
                (Ebinop Oshl
                  (Ebinop Oand (Ecast (Econst_int (Int.repr 222) tint) tuint)
                    (Ebinop Osub
                      (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                        (Econst_int (Int.repr 10) tint) tint)
                      (Econst_int (Int.repr 1) tint) tint) tuint)
                  (Econst_int (Int.repr 2) tint) tuint) tuint) tuint))
          (Sassign
            (Efield
              (Efield
                (Ederef (Etempvar __g__2 (tptr (Tunion __372 noattr)))
                  (Tunion __372 noattr)) _words (Tstruct __370 noattr)) _w1
              tuint)
            (Ebinop Oor
              (Ecast
                (Ebinop Oshl
                  (Ebinop Oand (Ecast (Econst_int (Int.repr 30) tint) tuint)
                    (Ebinop Osub
                      (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                        (Econst_int (Int.repr 10) tint) tint)
                      (Econst_int (Int.repr 1) tint) tint) tuint)
                  (Econst_int (Int.repr 14) tint) tuint) tuint)
              (Ecast
                (Ebinop Oshl
                  (Ebinop Oand (Ecast (Econst_int (Int.repr 220) tint) tuint)
                    (Ebinop Osub
                      (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                        (Econst_int (Int.repr 10) tint) tint)
                      (Econst_int (Int.repr 1) tint) tint) tuint)
                  (Econst_int (Int.repr 2) tint) tuint) tuint) tuint))))
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'4
                (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
              (Sassign (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                (Ebinop Oadd (Etempvar _t'4 (tptr (Tunion __372 noattr)))
                  (Econst_int (Int.repr 1) tint)
                  (tptr (Tunion __372 noattr)))))
            (Sset __g__3
              (Ecast (Etempvar _t'4 (tptr (Tunion __372 noattr)))
                (tptr (Tunion __372 noattr)))))
          (Ssequence
            (Sassign
              (Efield
                (Efield
                  (Ederef (Etempvar __g__3 (tptr (Tunion __372 noattr)))
                    (Tunion __372 noattr)) _words (Tstruct __370 noattr)) _w0
                tuint)
              (Ecast
                (Ebinop Oshl
                  (Ebinop Oand (Ecast (Econst_int (Int.repr 231) tint) tuint)
                    (Ebinop Osub
                      (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                        (Econst_int (Int.repr 8) tint) tint)
                      (Econst_int (Int.repr 1) tint) tint) tuint)
                  (Econst_int (Int.repr 24) tint) tuint) tuint))
            (Sassign
              (Efield
                (Efield
                  (Ederef (Etempvar __g__3 (tptr (Tunion __372 noattr)))
                    (Tunion __372 noattr)) _words (Tstruct __370 noattr)) _w1
                tuint) (Econst_int (Int.repr 0) tint))))
        (Ssequence
          (Ssequence
            (Ssequence
              (Ssequence
                (Sset _t'5
                  (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
                (Sassign
                  (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                  (Ebinop Oadd (Etempvar _t'5 (tptr (Tunion __372 noattr)))
                    (Econst_int (Int.repr 1) tint)
                    (tptr (Tunion __372 noattr)))))
              (Sset __g__4
                (Ecast (Etempvar _t'5 (tptr (Tunion __372 noattr)))
                  (tptr (Tunion __372 noattr)))))
            (Ssequence
              (Sassign
                (Efield
                  (Efield
                    (Ederef (Etempvar __g__4 (tptr (Tunion __372 noattr)))
                      (Tunion __372 noattr)) _words (Tstruct __370 noattr))
                  _w0 tuint)
                (Ecast
                  (Ebinop Oshl
                    (Ebinop Oand
                      (Ecast (Econst_int (Int.repr 247) tint) tuint)
                      (Ebinop Osub
                        (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                          (Econst_int (Int.repr 8) tint) tint)
                        (Econst_int (Int.repr 1) tint) tint) tuint)
                    (Econst_int (Int.repr 24) tint) tuint) tuint))
              (Sassign
                (Efield
                  (Efield
                    (Ederef (Etempvar __g__4 (tptr (Tunion __372 noattr)))
                      (Tunion __372 noattr)) _words (Tstruct __370 noattr))
                  _w1 tuint)
                (Ecast
                  (Ebinop Oor
                    (Ebinop Oshl
                      (Ebinop Oor
                        (Ebinop Oor
                          (Ebinop Oor
                            (Ebinop Oand
                              (Ebinop Oshl (Econst_int (Int.repr 255) tint)
                                (Econst_int (Int.repr 8) tint) tint)
                              (Econst_int (Int.repr 63488) tint) tint)
                            (Ebinop Oand
                              (Ebinop Oshl (Econst_int (Int.repr 255) tint)
                                (Econst_int (Int.repr 3) tint) tint)
                              (Econst_int (Int.repr 1984) tint) tint) tint)
                          (Ebinop Oand
                            (Ebinop Oshr (Econst_int (Int.repr 40) tint)
                              (Econst_int (Int.repr 2) tint) tint)
                            (Econst_int (Int.repr 62) tint) tint) tint)
                        (Ebinop Oand (Econst_int (Int.repr 1) tint)
                          (Econst_int (Int.repr 1) tint) tint) tint)
                      (Econst_int (Int.repr 16) tint) tint)
                    (Ebinop Oor
                      (Ebinop Oor
                        (Ebinop Oor
                          (Ebinop Oand
                            (Ebinop Oshl (Econst_int (Int.repr 255) tint)
                              (Econst_int (Int.repr 8) tint) tint)
                            (Econst_int (Int.repr 63488) tint) tint)
                          (Ebinop Oand
                            (Ebinop Oshl (Econst_int (Int.repr 255) tint)
                              (Econst_int (Int.repr 3) tint) tint)
                            (Econst_int (Int.repr 1984) tint) tint) tint)
                        (Ebinop Oand
                          (Ebinop Oshr (Econst_int (Int.repr 40) tint)
                            (Econst_int (Int.repr 2) tint) tint)
                          (Econst_int (Int.repr 62) tint) tint) tint)
                      (Ebinop Oand (Econst_int (Int.repr 1) tint)
                        (Econst_int (Int.repr 1) tint) tint) tint) tint)
                  tuint))))
          (Ssequence
            (Ssequence
              (Ssequence
                (Ssequence
                  (Sset _t'6
                    (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
                  (Sassign
                    (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                    (Ebinop Oadd (Etempvar _t'6 (tptr (Tunion __372 noattr)))
                      (Econst_int (Int.repr 1) tint)
                      (tptr (Tunion __372 noattr)))))
                (Sset __g__5
                  (Ecast (Etempvar _t'6 (tptr (Tunion __372 noattr)))
                    (tptr (Tunion __372 noattr)))))
              (Ssequence
                (Sassign
                  (Efield
                    (Efield
                      (Ederef (Etempvar __g__5 (tptr (Tunion __372 noattr)))
                        (Tunion __372 noattr)) _words (Tstruct __370 noattr))
                    _w0 tuint)
                  (Ebinop Oor
                    (Ebinop Oor
                      (Ecast
                        (Ebinop Oshl
                          (Ebinop Oand
                            (Ecast (Econst_int (Int.repr 246) tint) tuint)
                            (Ebinop Osub
                              (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                (Econst_int (Int.repr 8) tint) tint)
                              (Econst_int (Int.repr 1) tint) tint) tuint)
                          (Econst_int (Int.repr 24) tint) tuint) tuint)
                      (Ecast
                        (Ebinop Oshl
                          (Ebinop Oand
                            (Ecast (Econst_int (Int.repr 128) tint) tuint)
                            (Ebinop Osub
                              (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                (Econst_int (Int.repr 10) tint) tint)
                              (Econst_int (Int.repr 1) tint) tint) tuint)
                          (Econst_int (Int.repr 14) tint) tuint) tuint)
                      tuint)
                    (Ecast
                      (Ebinop Oshl
                        (Ebinop Oand
                          (Ecast (Econst_int (Int.repr 222) tint) tuint)
                          (Ebinop Osub
                            (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                              (Econst_int (Int.repr 10) tint) tint)
                            (Econst_int (Int.repr 1) tint) tint) tuint)
                        (Econst_int (Int.repr 2) tint) tuint) tuint) tuint))
                (Sassign
                  (Efield
                    (Efield
                      (Ederef (Etempvar __g__5 (tptr (Tunion __372 noattr)))
                        (Tunion __372 noattr)) _words (Tstruct __370 noattr))
                    _w1 tuint)
                  (Ebinop Oor
                    (Ecast
                      (Ebinop Oshl
                        (Ebinop Oand
                          (Ecast (Econst_int (Int.repr 79) tint) tuint)
                          (Ebinop Osub
                            (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                              (Econst_int (Int.repr 10) tint) tint)
                            (Econst_int (Int.repr 1) tint) tint) tuint)
                        (Econst_int (Int.repr 14) tint) tuint) tuint)
                    (Ecast
                      (Ebinop Oshl
                        (Ebinop Oand
                          (Ecast (Econst_int (Int.repr 220) tint) tuint)
                          (Ebinop Osub
                            (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                              (Econst_int (Int.repr 10) tint) tint)
                            (Econst_int (Int.repr 1) tint) tint) tuint)
                        (Econst_int (Int.repr 2) tint) tuint) tuint) tuint))))
            (Ssequence
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sset _t'7
                      (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
                    (Sassign
                      (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                      (Ebinop Oadd
                        (Etempvar _t'7 (tptr (Tunion __372 noattr)))
                        (Econst_int (Int.repr 1) tint)
                        (tptr (Tunion __372 noattr)))))
                  (Sset __g__6
                    (Ecast (Etempvar _t'7 (tptr (Tunion __372 noattr)))
                      (tptr (Tunion __372 noattr)))))
                (Ssequence
                  (Sassign
                    (Efield
                      (Efield
                        (Ederef
                          (Etempvar __g__6 (tptr (Tunion __372 noattr)))
                          (Tunion __372 noattr)) _words
                        (Tstruct __370 noattr)) _w0 tuint)
                    (Ecast
                      (Ebinop Oshl
                        (Ebinop Oand
                          (Ecast (Econst_int (Int.repr 231) tint) tuint)
                          (Ebinop Osub
                            (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                              (Econst_int (Int.repr 8) tint) tint)
                            (Econst_int (Int.repr 1) tint) tint) tuint)
                        (Econst_int (Int.repr 24) tint) tuint) tuint))
                  (Sassign
                    (Efield
                      (Efield
                        (Ederef
                          (Etempvar __g__6 (tptr (Tunion __372 noattr)))
                          (Tunion __372 noattr)) _words
                        (Tstruct __370 noattr)) _w1 tuint)
                    (Econst_int (Int.repr 0) tint))))
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'8
                        (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
                      (Sassign
                        (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                        (Ebinop Oadd
                          (Etempvar _t'8 (tptr (Tunion __372 noattr)))
                          (Econst_int (Int.repr 1) tint)
                          (tptr (Tunion __372 noattr)))))
                    (Sset __g__7
                      (Ecast (Etempvar _t'8 (tptr (Tunion __372 noattr)))
                        (tptr (Tunion __372 noattr)))))
                  (Ssequence
                    (Sassign
                      (Efield
                        (Efield
                          (Ederef
                            (Etempvar __g__7 (tptr (Tunion __372 noattr)))
                            (Tunion __372 noattr)) _words
                          (Tstruct __370 noattr)) _w0 tuint)
                      (Ecast
                        (Ebinop Oshl
                          (Ebinop Oand
                            (Ecast (Econst_int (Int.repr 247) tint) tuint)
                            (Ebinop Osub
                              (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                (Econst_int (Int.repr 8) tint) tint)
                              (Econst_int (Int.repr 1) tint) tint) tuint)
                          (Econst_int (Int.repr 24) tint) tuint) tuint))
                    (Sassign
                      (Efield
                        (Efield
                          (Ederef
                            (Etempvar __g__7 (tptr (Tunion __372 noattr)))
                            (Tunion __372 noattr)) _words
                          (Tstruct __370 noattr)) _w1 tuint)
                      (Ecast
                        (Ebinop Oor
                          (Ebinop Oshl
                            (Ebinop Oor
                              (Ebinop Oor
                                (Ebinop Oor
                                  (Ebinop Oand
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 255) tint)
                                      (Econst_int (Int.repr 8) tint) tint)
                                    (Econst_int (Int.repr 63488) tint) tint)
                                  (Ebinop Oand
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 120) tint)
                                      (Econst_int (Int.repr 3) tint) tint)
                                    (Econst_int (Int.repr 1984) tint) tint)
                                  tint)
                                (Ebinop Oand
                                  (Ebinop Oshr
                                    (Econst_int (Int.repr 40) tint)
                                    (Econst_int (Int.repr 2) tint) tint)
                                  (Econst_int (Int.repr 62) tint) tint) tint)
                              (Ebinop Oand (Econst_int (Int.repr 1) tint)
                                (Econst_int (Int.repr 1) tint) tint) tint)
                            (Econst_int (Int.repr 16) tint) tint)
                          (Ebinop Oor
                            (Ebinop Oor
                              (Ebinop Oor
                                (Ebinop Oand
                                  (Ebinop Oshl
                                    (Econst_int (Int.repr 255) tint)
                                    (Econst_int (Int.repr 8) tint) tint)
                                  (Econst_int (Int.repr 63488) tint) tint)
                                (Ebinop Oand
                                  (Ebinop Oshl
                                    (Econst_int (Int.repr 120) tint)
                                    (Econst_int (Int.repr 3) tint) tint)
                                  (Econst_int (Int.repr 1984) tint) tint)
                                tint)
                              (Ebinop Oand
                                (Ebinop Oshr (Econst_int (Int.repr 40) tint)
                                  (Econst_int (Int.repr 2) tint) tint)
                                (Econst_int (Int.repr 62) tint) tint) tint)
                            (Ebinop Oand (Econst_int (Int.repr 1) tint)
                              (Econst_int (Int.repr 1) tint) tint) tint)
                          tint) tuint))))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Sset _t'9
                          (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
                        (Sassign
                          (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                          (Ebinop Oadd
                            (Etempvar _t'9 (tptr (Tunion __372 noattr)))
                            (Econst_int (Int.repr 1) tint)
                            (tptr (Tunion __372 noattr)))))
                      (Sset __g__8
                        (Ecast (Etempvar _t'9 (tptr (Tunion __372 noattr)))
                          (tptr (Tunion __372 noattr)))))
                    (Ssequence
                      (Sassign
                        (Efield
                          (Efield
                            (Ederef
                              (Etempvar __g__8 (tptr (Tunion __372 noattr)))
                              (Tunion __372 noattr)) _words
                            (Tstruct __370 noattr)) _w0 tuint)
                        (Ebinop Oor
                          (Ebinop Oor
                            (Ecast
                              (Ebinop Oshl
                                (Ebinop Oand
                                  (Ecast (Econst_int (Int.repr 246) tint)
                                    tuint)
                                  (Ebinop Osub
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 8) tint) tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  tuint) (Econst_int (Int.repr 24) tint)
                                tuint) tuint)
                            (Ecast
                              (Ebinop Oshl
                                (Ebinop Oand
                                  (Ecast (Econst_int (Int.repr 177) tint)
                                    tuint)
                                  (Ebinop Osub
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 10) tint) tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  tuint) (Econst_int (Int.repr 14) tint)
                                tuint) tuint) tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 222) tint)
                                  tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 10) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 2) tint) tuint) tuint)
                          tuint))
                      (Sassign
                        (Efield
                          (Efield
                            (Ederef
                              (Etempvar __g__8 (tptr (Tunion __372 noattr)))
                              (Tunion __372 noattr)) _words
                            (Tstruct __370 noattr)) _w1 tuint)
                        (Ebinop Oor
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 128) tint)
                                  tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 10) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 14) tint) tuint) tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 220) tint)
                                  tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 10) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 2) tint) tuint) tuint)
                          tuint))))
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Sset _t'10
                            (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
                          (Sassign
                            (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                            (Ebinop Oadd
                              (Etempvar _t'10 (tptr (Tunion __372 noattr)))
                              (Econst_int (Int.repr 1) tint)
                              (tptr (Tunion __372 noattr)))))
                        (Sset __g__9
                          (Ecast
                            (Etempvar _t'10 (tptr (Tunion __372 noattr)))
                            (tptr (Tunion __372 noattr)))))
                      (Ssequence
                        (Sassign
                          (Efield
                            (Efield
                              (Ederef
                                (Etempvar __g__9 (tptr (Tunion __372 noattr)))
                                (Tunion __372 noattr)) _words
                              (Tstruct __370 noattr)) _w0 tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 231) tint)
                                  tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 8) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 24) tint) tuint) tuint))
                        (Sassign
                          (Efield
                            (Efield
                              (Ederef
                                (Etempvar __g__9 (tptr (Tunion __372 noattr)))
                                (Tunion __372 noattr)) _words
                              (Tstruct __370 noattr)) _w1 tuint)
                          (Econst_int (Int.repr 0) tint))))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'11
                              (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
                            (Sassign
                              (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                              (Ebinop Oadd
                                (Etempvar _t'11 (tptr (Tunion __372 noattr)))
                                (Econst_int (Int.repr 1) tint)
                                (tptr (Tunion __372 noattr)))))
                          (Sset __g__10
                            (Ecast
                              (Etempvar _t'11 (tptr (Tunion __372 noattr)))
                              (tptr (Tunion __372 noattr)))))
                        (Ssequence
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar __g__10 (tptr (Tunion __372 noattr)))
                                  (Tunion __372 noattr)) _words
                                (Tstruct __370 noattr)) _w0 tuint)
                            (Ecast
                              (Ebinop Oshl
                                (Ebinop Oand
                                  (Ecast (Econst_int (Int.repr 247) tint)
                                    tuint)
                                  (Ebinop Osub
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 8) tint) tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  tuint) (Econst_int (Int.repr 24) tint)
                                tuint) tuint))
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar __g__10 (tptr (Tunion __372 noattr)))
                                  (Tunion __372 noattr)) _words
                                (Tstruct __370 noattr)) _w1 tuint)
                            (Ecast
                              (Ebinop Oor
                                (Ebinop Oshl
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Ebinop Oand
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 255) tint)
                                            (Econst_int (Int.repr 8) tint)
                                            tint)
                                          (Econst_int (Int.repr 63488) tint)
                                          tint)
                                        (Ebinop Oand
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 40) tint)
                                            (Econst_int (Int.repr 3) tint)
                                            tint)
                                          (Econst_int (Int.repr 1984) tint)
                                          tint) tint)
                                      (Ebinop Oand
                                        (Ebinop Oshr
                                          (Econst_int (Int.repr 40) tint)
                                          (Econst_int (Int.repr 2) tint)
                                          tint)
                                        (Econst_int (Int.repr 62) tint) tint)
                                      tint)
                                    (Ebinop Oand
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tint) (Econst_int (Int.repr 16) tint)
                                  tint)
                                (Ebinop Oor
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ebinop Oand
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 255) tint)
                                          (Econst_int (Int.repr 8) tint)
                                          tint)
                                        (Econst_int (Int.repr 63488) tint)
                                        tint)
                                      (Ebinop Oand
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 40) tint)
                                          (Econst_int (Int.repr 3) tint)
                                          tint)
                                        (Econst_int (Int.repr 1984) tint)
                                        tint) tint)
                                    (Ebinop Oand
                                      (Ebinop Oshr
                                        (Econst_int (Int.repr 40) tint)
                                        (Econst_int (Int.repr 2) tint) tint)
                                      (Econst_int (Int.repr 62) tint) tint)
                                    tint)
                                  (Ebinop Oand (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  tint) tint) tuint))))
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'12
                              (Evar _gDisplayListHead (tptr (Tunion __372 noattr))))
                            (Sassign
                              (Evar _gDisplayListHead (tptr (Tunion __372 noattr)))
                              (Ebinop Oadd
                                (Etempvar _t'12 (tptr (Tunion __372 noattr)))
                                (Econst_int (Int.repr 1) tint)
                                (tptr (Tunion __372 noattr)))))
                          (Sset __g__11
                            (Ecast
                              (Etempvar _t'12 (tptr (Tunion __372 noattr)))
                              (tptr (Tunion __372 noattr)))))
                        (Ssequence
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar __g__11 (tptr (Tunion __372 noattr)))
                                  (Tunion __372 noattr)) _words
                                (Tstruct __370 noattr)) _w0 tuint)
                            (Ebinop Oor
                              (Ebinop Oor
                                (Ecast
                                  (Ebinop Oshl
                                    (Ebinop Oand
                                      (Ecast (Econst_int (Int.repr 246) tint)
                                        tuint)
                                      (Ebinop Osub
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 1) tint)
                                          (Econst_int (Int.repr 8) tint)
                                          tint)
                                        (Econst_int (Int.repr 1) tint) tint)
                                      tuint) (Econst_int (Int.repr 24) tint)
                                    tuint) tuint)
                                (Ecast
                                  (Ebinop Oshl
                                    (Ebinop Oand
                                      (Ecast (Econst_int (Int.repr 226) tint)
                                        tuint)
                                      (Ebinop Osub
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 1) tint)
                                          (Econst_int (Int.repr 10) tint)
                                          tint)
                                        (Econst_int (Int.repr 1) tint) tint)
                                      tuint) (Econst_int (Int.repr 14) tint)
                                    tuint) tuint) tuint)
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast (Econst_int (Int.repr 222) tint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 10) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tuint) (Econst_int (Int.repr 2) tint)
                                  tuint) tuint) tuint))
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar __g__11 (tptr (Tunion __372 noattr)))
                                  (Tunion __372 noattr)) _words
                                (Tstruct __370 noattr)) _w1 tuint)
                            (Ebinop Oor
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast (Econst_int (Int.repr 177) tint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 10) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tuint) (Econst_int (Int.repr 14) tint)
                                  tuint) tuint)
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast (Econst_int (Int.repr 220) tint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 10) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tuint) (Econst_int (Int.repr 2) tint)
                                  tuint) tuint) tuint)))))))))))))))
|}.

Definition f_draw_profiler_mode_1 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((_i, tint) ::
               (_profiler, (tptr (Tstruct _ProfilerFrameData noattr))) ::
               (_clockBase, tulong) :: (_t'21, tshort) :: (_t'20, tulong) ::
               (_t'19, tulong) :: (_t'18, tulong) :: (_t'17, tulong) ::
               (_t'16, tulong) :: (_t'15, tulong) :: (_t'14, tulong) ::
               (_t'13, tulong) :: (_t'12, tshort) :: (_t'11, tshort) ::
               (_t'10, tulong) :: (_t'9, tulong) :: (_t'8, tulong) ::
               (_t'7, tulong) :: (_t'6, tulong) :: (_t'5, tulong) ::
               (_t'4, tshort) :: (_t'3, tshort) :: (_t'2, tulong) ::
               (_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'21 (Evar _gCurrentFrameIndex1 tshort))
    (Sset _profiler
      (Ebinop Oadd
        (Evar _gProfilerFrameData (tarray (Tstruct _ProfilerFrameData noattr) 2))
        (Ebinop Oxor (Etempvar _t'21 tshort) (Econst_int (Int.repr 1) tint)
          tint) (tptr (Tstruct _ProfilerFrameData noattr)))))
  (Ssequence
    (Ssequence
      (Sset _t'19
        (Ederef
          (Ebinop Oadd
            (Efield
              (Ederef
                (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                (Tstruct _ProfilerFrameData noattr)) _soundTimes
              (tarray tulong 8)) (Econst_int (Int.repr 0) tint)
            (tptr tulong)) tulong))
      (Ssequence
        (Sset _t'20 (Evar _osClockRate tulong))
        (Sset _clockBase
          (Ebinop Osub (Etempvar _t'19 tulong)
            (Ebinop Odiv
              (Ebinop Omul (Econst_int (Int.repr 16433) tint)
                (Etempvar _t'20 tulong) tulong)
              (Econst_int (Int.repr 1000000) tint) tulong) tulong))))
    (Ssequence
      (Ssequence
        (Sset _t'17
          (Ederef
            (Ebinop Oadd
              (Efield
                (Ederef
                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                  (Tstruct _ProfilerFrameData noattr)) _gameTimes
                (tarray tulong 5)) (Econst_int (Int.repr 0) tint)
              (tptr tulong)) tulong))
        (Ssequence
          (Sset _t'18
            (Ederef
              (Ebinop Oadd
                (Efield
                  (Ederef
                    (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                    (Tstruct _ProfilerFrameData noattr)) _gameTimes
                  (tarray tulong 5)) (Econst_int (Int.repr 1) tint)
                (tptr tulong)) tulong))
          (Scall None
            (Evar _draw_profiler_bar (Tfunction
                                       (tulong :: tulong :: tulong ::
                                        tshort :: tushort :: nil) tvoid
                                       cc_default))
            ((Etempvar _clockBase tulong) :: (Etempvar _t'17 tulong) ::
             (Etempvar _t'18 tulong) :: (Econst_int (Int.repr 212) tint) ::
             (Ebinop Oor
               (Ebinop Oor
                 (Ebinop Oor
                   (Ebinop Oand
                     (Ebinop Oshl (Econst_int (Int.repr 255) tint)
                       (Econst_int (Int.repr 8) tint) tint)
                     (Econst_int (Int.repr 63488) tint) tint)
                   (Ebinop Oand
                     (Ebinop Oshl (Econst_int (Int.repr 255) tint)
                       (Econst_int (Int.repr 3) tint) tint)
                     (Econst_int (Int.repr 1984) tint) tint) tint)
                 (Ebinop Oand
                   (Ebinop Oshr (Econst_int (Int.repr 40) tint)
                     (Econst_int (Int.repr 2) tint) tint)
                   (Econst_int (Int.repr 62) tint) tint) tint)
               (Ebinop Oand (Econst_int (Int.repr 1) tint)
                 (Econst_int (Int.repr 1) tint) tint) tint) :: nil))))
      (Ssequence
        (Ssequence
          (Sset _t'15
            (Ederef
              (Ebinop Oadd
                (Efield
                  (Ederef
                    (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                    (Tstruct _ProfilerFrameData noattr)) _gameTimes
                  (tarray tulong 5)) (Econst_int (Int.repr 1) tint)
                (tptr tulong)) tulong))
          (Ssequence
            (Sset _t'16
              (Ederef
                (Ebinop Oadd
                  (Efield
                    (Ederef
                      (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                      (Tstruct _ProfilerFrameData noattr)) _gameTimes
                    (tarray tulong 5)) (Econst_int (Int.repr 2) tint)
                  (tptr tulong)) tulong))
            (Scall None
              (Evar _draw_profiler_bar (Tfunction
                                         (tulong :: tulong :: tulong ::
                                          tshort :: tushort :: nil) tvoid
                                         cc_default))
              ((Etempvar _clockBase tulong) :: (Etempvar _t'15 tulong) ::
               (Etempvar _t'16 tulong) :: (Econst_int (Int.repr 212) tint) ::
               (Ebinop Oor
                 (Ebinop Oor
                   (Ebinop Oor
                     (Ebinop Oand
                       (Ebinop Oshl (Econst_int (Int.repr 255) tint)
                         (Econst_int (Int.repr 8) tint) tint)
                       (Econst_int (Int.repr 63488) tint) tint)
                     (Ebinop Oand
                       (Ebinop Oshl (Econst_int (Int.repr 120) tint)
                         (Econst_int (Int.repr 3) tint) tint)
                       (Econst_int (Int.repr 1984) tint) tint) tint)
                   (Ebinop Oand
                     (Ebinop Oshr (Econst_int (Int.repr 40) tint)
                       (Econst_int (Int.repr 2) tint) tint)
                     (Econst_int (Int.repr 62) tint) tint) tint)
                 (Ebinop Oand (Econst_int (Int.repr 1) tint)
                   (Econst_int (Int.repr 1) tint) tint) tint) :: nil))))
        (Ssequence
          (Ssequence
            (Sset _t'13
              (Ederef
                (Ebinop Oadd
                  (Efield
                    (Ederef
                      (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                      (Tstruct _ProfilerFrameData noattr)) _gameTimes
                    (tarray tulong 5)) (Econst_int (Int.repr 2) tint)
                  (tptr tulong)) tulong))
            (Ssequence
              (Sset _t'14
                (Ederef
                  (Ebinop Oadd
                    (Efield
                      (Ederef
                        (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                        (Tstruct _ProfilerFrameData noattr)) _gameTimes
                      (tarray tulong 5)) (Econst_int (Int.repr 3) tint)
                    (tptr tulong)) tulong))
              (Scall None
                (Evar _draw_profiler_bar (Tfunction
                                           (tulong :: tulong :: tulong ::
                                            tshort :: tushort :: nil) tvoid
                                           cc_default))
                ((Etempvar _clockBase tulong) :: (Etempvar _t'13 tulong) ::
                 (Etempvar _t'14 tulong) ::
                 (Econst_int (Int.repr 212) tint) ::
                 (Ebinop Oor
                   (Ebinop Oor
                     (Ebinop Oor
                       (Ebinop Oand
                         (Ebinop Oshl (Econst_int (Int.repr 40) tint)
                           (Econst_int (Int.repr 8) tint) tint)
                         (Econst_int (Int.repr 63488) tint) tint)
                       (Ebinop Oand
                         (Ebinop Oshl (Econst_int (Int.repr 192) tint)
                           (Econst_int (Int.repr 3) tint) tint)
                         (Econst_int (Int.repr 1984) tint) tint) tint)
                     (Ebinop Oand
                       (Ebinop Oshr (Econst_int (Int.repr 230) tint)
                         (Econst_int (Int.repr 2) tint) tint)
                       (Econst_int (Int.repr 62) tint) tint) tint)
                   (Ebinop Oand (Econst_int (Int.repr 1) tint)
                     (Econst_int (Int.repr 1) tint) tint) tint) :: nil))))
          (Ssequence
            (Ssequence
              (Sset _t'12
                (Efield
                  (Ederef
                    (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                    (Tstruct _ProfilerFrameData noattr)) _numSoundTimes
                  tshort))
              (Sassign
                (Efield
                  (Ederef
                    (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                    (Tstruct _ProfilerFrameData noattr)) _numSoundTimes
                  tshort)
                (Ebinop Oand (Etempvar _t'12 tshort)
                  (Econst_int (Int.repr 65534) tint) tint)))
            (Ssequence
              (Ssequence
                (Sset _i (Econst_int (Int.repr 0) tint))
                (Sloop
                  (Ssequence
                    (Ssequence
                      (Sset _t'11
                        (Efield
                          (Ederef
                            (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                            (Tstruct _ProfilerFrameData noattr))
                          _numSoundTimes tshort))
                      (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                     (Etempvar _t'11 tshort) tint)
                        Sskip
                        Sbreak))
                    (Ssequence
                      (Sset _t'9
                        (Ederef
                          (Ebinop Oadd
                            (Efield
                              (Ederef
                                (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                (Tstruct _ProfilerFrameData noattr))
                              _soundTimes (tarray tulong 8))
                            (Etempvar _i tint) (tptr tulong)) tulong))
                      (Ssequence
                        (Sset _t'10
                          (Ederef
                            (Ebinop Oadd
                              (Efield
                                (Ederef
                                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                  (Tstruct _ProfilerFrameData noattr))
                                _soundTimes (tarray tulong 8))
                              (Ebinop Oadd (Etempvar _i tint)
                                (Econst_int (Int.repr 1) tint) tint)
                              (tptr tulong)) tulong))
                        (Scall None
                          (Evar _draw_profiler_bar (Tfunction
                                                     (tulong :: tulong ::
                                                      tulong :: tshort ::
                                                      tushort :: nil) tvoid
                                                     cc_default))
                          ((Etempvar _clockBase tulong) ::
                           (Etempvar _t'9 tulong) ::
                           (Etempvar _t'10 tulong) ::
                           (Econst_int (Int.repr 212) tint) ::
                           (Ebinop Oor
                             (Ebinop Oor
                               (Ebinop Oor
                                 (Ebinop Oand
                                   (Ebinop Oshl
                                     (Econst_int (Int.repr 255) tint)
                                     (Econst_int (Int.repr 8) tint) tint)
                                   (Econst_int (Int.repr 63488) tint) tint)
                                 (Ebinop Oand
                                   (Ebinop Oshl
                                     (Econst_int (Int.repr 40) tint)
                                     (Econst_int (Int.repr 3) tint) tint)
                                   (Econst_int (Int.repr 1984) tint) tint)
                                 tint)
                               (Ebinop Oand
                                 (Ebinop Oshr (Econst_int (Int.repr 40) tint)
                                   (Econst_int (Int.repr 2) tint) tint)
                                 (Econst_int (Int.repr 62) tint) tint) tint)
                             (Ebinop Oand (Econst_int (Int.repr 1) tint)
                               (Econst_int (Int.repr 1) tint) tint) tint) ::
                           nil)))))
                  (Sset _i
                    (Ebinop Oadd (Etempvar _i tint)
                      (Econst_int (Int.repr 2) tint) tint))))
              (Ssequence
                (Ssequence
                  (Sset _t'7
                    (Ederef
                      (Ebinop Oadd
                        (Efield
                          (Ederef
                            (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                            (Tstruct _ProfilerFrameData noattr)) _gfxTimes
                          (tarray tulong 3)) (Econst_int (Int.repr 0) tint)
                        (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _t'8
                      (Ederef
                        (Ebinop Oadd
                          (Efield
                            (Ederef
                              (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                              (Tstruct _ProfilerFrameData noattr)) _gfxTimes
                            (tarray tulong 3)) (Econst_int (Int.repr 1) tint)
                          (tptr tulong)) tulong))
                    (Scall None
                      (Evar _draw_profiler_bar (Tfunction
                                                 (tulong :: tulong ::
                                                  tulong :: tshort ::
                                                  tushort :: nil) tvoid
                                                 cc_default))
                      ((Etempvar _clockBase tulong) ::
                       (Etempvar _t'7 tulong) :: (Etempvar _t'8 tulong) ::
                       (Econst_int (Int.repr 216) tint) ::
                       (Ebinop Oor
                         (Ebinop Oor
                           (Ebinop Oor
                             (Ebinop Oand
                               (Ebinop Oshl (Econst_int (Int.repr 255) tint)
                                 (Econst_int (Int.repr 8) tint) tint)
                               (Econst_int (Int.repr 63488) tint) tint)
                             (Ebinop Oand
                               (Ebinop Oshl (Econst_int (Int.repr 255) tint)
                                 (Econst_int (Int.repr 3) tint) tint)
                               (Econst_int (Int.repr 1984) tint) tint) tint)
                           (Ebinop Oand
                             (Ebinop Oshr (Econst_int (Int.repr 40) tint)
                               (Econst_int (Int.repr 2) tint) tint)
                             (Econst_int (Int.repr 62) tint) tint) tint)
                         (Ebinop Oand (Econst_int (Int.repr 1) tint)
                           (Econst_int (Int.repr 1) tint) tint) tint) :: nil))))
                (Ssequence
                  (Ssequence
                    (Sset _t'5
                      (Ederef
                        (Ebinop Oadd
                          (Efield
                            (Ederef
                              (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                              (Tstruct _ProfilerFrameData noattr)) _gfxTimes
                            (tarray tulong 3)) (Econst_int (Int.repr 1) tint)
                          (tptr tulong)) tulong))
                    (Ssequence
                      (Sset _t'6
                        (Ederef
                          (Ebinop Oadd
                            (Efield
                              (Ederef
                                (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                (Tstruct _ProfilerFrameData noattr))
                              _gfxTimes (tarray tulong 3))
                            (Econst_int (Int.repr 2) tint) (tptr tulong))
                          tulong))
                      (Scall None
                        (Evar _draw_profiler_bar (Tfunction
                                                   (tulong :: tulong ::
                                                    tulong :: tshort ::
                                                    tushort :: nil) tvoid
                                                   cc_default))
                        ((Etempvar _clockBase tulong) ::
                         (Etempvar _t'5 tulong) :: (Etempvar _t'6 tulong) ::
                         (Econst_int (Int.repr 216) tint) ::
                         (Ebinop Oor
                           (Ebinop Oor
                             (Ebinop Oor
                               (Ebinop Oand
                                 (Ebinop Oshl
                                   (Econst_int (Int.repr 255) tint)
                                   (Econst_int (Int.repr 8) tint) tint)
                                 (Econst_int (Int.repr 63488) tint) tint)
                               (Ebinop Oand
                                 (Ebinop Oshl
                                   (Econst_int (Int.repr 120) tint)
                                   (Econst_int (Int.repr 3) tint) tint)
                                 (Econst_int (Int.repr 1984) tint) tint)
                               tint)
                             (Ebinop Oand
                               (Ebinop Oshr (Econst_int (Int.repr 40) tint)
                                 (Econst_int (Int.repr 2) tint) tint)
                               (Econst_int (Int.repr 62) tint) tint) tint)
                           (Ebinop Oand (Econst_int (Int.repr 1) tint)
                             (Econst_int (Int.repr 1) tint) tint) tint) ::
                         nil))))
                  (Ssequence
                    (Ssequence
                      (Sset _t'4
                        (Efield
                          (Ederef
                            (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                            (Tstruct _ProfilerFrameData noattr))
                          _numVblankTimes tshort))
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                            (Tstruct _ProfilerFrameData noattr))
                          _numVblankTimes tshort)
                        (Ebinop Oand (Etempvar _t'4 tshort)
                          (Econst_int (Int.repr 65534) tint) tint)))
                    (Ssequence
                      (Ssequence
                        (Sset _i (Econst_int (Int.repr 0) tint))
                        (Sloop
                          (Ssequence
                            (Ssequence
                              (Sset _t'3
                                (Efield
                                  (Ederef
                                    (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                    (Tstruct _ProfilerFrameData noattr))
                                  _numVblankTimes tshort))
                              (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                             (Etempvar _t'3 tshort) tint)
                                Sskip
                                Sbreak))
                            (Ssequence
                              (Sset _t'1
                                (Ederef
                                  (Ebinop Oadd
                                    (Efield
                                      (Ederef
                                        (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                        (Tstruct _ProfilerFrameData noattr))
                                      _vblankTimes (tarray tulong 8))
                                    (Etempvar _i tint) (tptr tulong)) tulong))
                              (Ssequence
                                (Sset _t'2
                                  (Ederef
                                    (Ebinop Oadd
                                      (Efield
                                        (Ederef
                                          (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                          (Tstruct _ProfilerFrameData noattr))
                                        _vblankTimes (tarray tulong 8))
                                      (Ebinop Oadd (Etempvar _i tint)
                                        (Econst_int (Int.repr 1) tint) tint)
                                      (tptr tulong)) tulong))
                                (Scall None
                                  (Evar _draw_profiler_bar (Tfunction
                                                             (tulong ::
                                                              tulong ::
                                                              tulong ::
                                                              tshort ::
                                                              tushort :: nil)
                                                             tvoid
                                                             cc_default))
                                  ((Etempvar _clockBase tulong) ::
                                   (Etempvar _t'1 tulong) ::
                                   (Etempvar _t'2 tulong) ::
                                   (Econst_int (Int.repr 216) tint) ::
                                   (Ebinop Oor
                                     (Ebinop Oor
                                       (Ebinop Oor
                                         (Ebinop Oand
                                           (Ebinop Oshl
                                             (Econst_int (Int.repr 255) tint)
                                             (Econst_int (Int.repr 8) tint)
                                             tint)
                                           (Econst_int (Int.repr 63488) tint)
                                           tint)
                                         (Ebinop Oand
                                           (Ebinop Oshl
                                             (Econst_int (Int.repr 40) tint)
                                             (Econst_int (Int.repr 3) tint)
                                             tint)
                                           (Econst_int (Int.repr 1984) tint)
                                           tint) tint)
                                       (Ebinop Oand
                                         (Ebinop Oshr
                                           (Econst_int (Int.repr 40) tint)
                                           (Econst_int (Int.repr 2) tint)
                                           tint)
                                         (Econst_int (Int.repr 62) tint)
                                         tint) tint)
                                     (Ebinop Oand
                                       (Econst_int (Int.repr 1) tint)
                                       (Econst_int (Int.repr 1) tint) tint)
                                     tint) :: nil)))))
                          (Sset _i
                            (Ebinop Oadd (Etempvar _i tint)
                              (Econst_int (Int.repr 2) tint) tint))))
                      (Scall None
                        (Evar _draw_reference_profiler_bars (Tfunction nil
                                                              tvoid
                                                              cc_default))
                        nil))))))))))))
|}.

Definition f_draw_profiler_mode_0 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((_i, tint) ::
               (_profiler, (tptr (Tstruct _ProfilerFrameData noattr))) ::
               (_clockStart, tulong) :: (_levelScriptDuration, tulong) ::
               (_renderDuration, tulong) :: (_taskStart, tulong) ::
               (_rspDuration, tulong) :: (_rdpDuration, tulong) ::
               (_vblank, tulong) :: (_soundDuration, tulong) ::
               (_t'1, tulong) :: (_t'25, tshort) :: (_t'24, tulong) ::
               (_t'23, tulong) :: (_t'22, tulong) :: (_t'21, tulong) ::
               (_t'20, tulong) :: (_t'19, tulong) :: (_t'18, tulong) ::
               (_t'17, tulong) :: (_t'16, tulong) :: (_t'15, tulong) ::
               (_t'14, tulong) :: (_t'13, tshort) :: (_t'12, tshort) ::
               (_t'11, tulong) :: (_t'10, tulong) :: (_t'9, tulong) ::
               (_t'8, tulong) :: (_t'7, tulong) :: (_t'6, tulong) ::
               (_t'5, tshort) :: (_t'4, tshort) :: (_t'3, tulong) ::
               (_t'2, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'25 (Evar _gCurrentFrameIndex1 tshort))
    (Sset _profiler
      (Ebinop Oadd
        (Evar _gProfilerFrameData (tarray (Tstruct _ProfilerFrameData noattr) 2))
        (Ebinop Oxor (Etempvar _t'25 tshort) (Econst_int (Int.repr 1) tint)
          tint) (tptr (Tstruct _ProfilerFrameData noattr)))))
  (Ssequence
    (Ssequence
      (Ssequence
        (Sset _t'21
          (Ederef
            (Ebinop Oadd
              (Efield
                (Ederef
                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                  (Tstruct _ProfilerFrameData noattr)) _gameTimes
                (tarray tulong 5)) (Econst_int (Int.repr 0) tint)
              (tptr tulong)) tulong))
        (Ssequence
          (Sset _t'22
            (Ederef
              (Ebinop Oadd
                (Efield
                  (Ederef
                    (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                    (Tstruct _ProfilerFrameData noattr)) _soundTimes
                  (tarray tulong 8)) (Econst_int (Int.repr 0) tint)
                (tptr tulong)) tulong))
          (Sifthenelse (Ebinop Ole (Etempvar _t'21 tulong)
                         (Etempvar _t'22 tulong) tint)
            (Ssequence
              (Sset _t'24
                (Ederef
                  (Ebinop Oadd
                    (Efield
                      (Ederef
                        (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                        (Tstruct _ProfilerFrameData noattr)) _gameTimes
                      (tarray tulong 5)) (Econst_int (Int.repr 0) tint)
                    (tptr tulong)) tulong))
              (Sset _t'1 (Ecast (Etempvar _t'24 tulong) tulong)))
            (Ssequence
              (Sset _t'23
                (Ederef
                  (Ebinop Oadd
                    (Efield
                      (Ederef
                        (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                        (Tstruct _ProfilerFrameData noattr)) _soundTimes
                      (tarray tulong 8)) (Econst_int (Int.repr 0) tint)
                    (tptr tulong)) tulong))
              (Sset _t'1 (Ecast (Etempvar _t'23 tulong) tulong))))))
      (Sset _clockStart (Etempvar _t'1 tulong)))
    (Ssequence
      (Ssequence
        (Sset _t'20
          (Ederef
            (Ebinop Oadd
              (Efield
                (Ederef
                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                  (Tstruct _ProfilerFrameData noattr)) _gameTimes
                (tarray tulong 5)) (Econst_int (Int.repr 1) tint)
              (tptr tulong)) tulong))
        (Sset _levelScriptDuration
          (Ebinop Osub (Etempvar _t'20 tulong) (Etempvar _clockStart tulong)
            tulong)))
      (Ssequence
        (Ssequence
          (Sset _t'18
            (Ederef
              (Ebinop Oadd
                (Efield
                  (Ederef
                    (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                    (Tstruct _ProfilerFrameData noattr)) _gameTimes
                  (tarray tulong 5)) (Econst_int (Int.repr 2) tint)
                (tptr tulong)) tulong))
          (Ssequence
            (Sset _t'19
              (Ederef
                (Ebinop Oadd
                  (Efield
                    (Ederef
                      (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                      (Tstruct _ProfilerFrameData noattr)) _gameTimes
                    (tarray tulong 5)) (Econst_int (Int.repr 1) tint)
                  (tptr tulong)) tulong))
            (Sset _renderDuration
              (Ebinop Osub (Etempvar _t'18 tulong) (Etempvar _t'19 tulong)
                tulong))))
        (Ssequence
          (Sset _taskStart (Ecast (Econst_int (Int.repr 0) tint) tulong))
          (Ssequence
            (Ssequence
              (Sset _t'16
                (Ederef
                  (Ebinop Oadd
                    (Efield
                      (Ederef
                        (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                        (Tstruct _ProfilerFrameData noattr)) _gfxTimes
                      (tarray tulong 3)) (Econst_int (Int.repr 1) tint)
                    (tptr tulong)) tulong))
              (Ssequence
                (Sset _t'17
                  (Ederef
                    (Ebinop Oadd
                      (Efield
                        (Ederef
                          (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                          (Tstruct _ProfilerFrameData noattr)) _gfxTimes
                        (tarray tulong 3)) (Econst_int (Int.repr 0) tint)
                      (tptr tulong)) tulong))
                (Sset _rspDuration
                  (Ebinop Osub (Etempvar _t'16 tulong)
                    (Etempvar _t'17 tulong) tulong))))
            (Ssequence
              (Ssequence
                (Sset _t'14
                  (Ederef
                    (Ebinop Oadd
                      (Efield
                        (Ederef
                          (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                          (Tstruct _ProfilerFrameData noattr)) _gfxTimes
                        (tarray tulong 3)) (Econst_int (Int.repr 2) tint)
                      (tptr tulong)) tulong))
                (Ssequence
                  (Sset _t'15
                    (Ederef
                      (Ebinop Oadd
                        (Efield
                          (Ederef
                            (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                            (Tstruct _ProfilerFrameData noattr)) _gfxTimes
                          (tarray tulong 3)) (Econst_int (Int.repr 0) tint)
                        (tptr tulong)) tulong))
                  (Sset _rdpDuration
                    (Ebinop Osub (Etempvar _t'14 tulong)
                      (Etempvar _t'15 tulong) tulong))))
              (Ssequence
                (Sset _vblank (Ecast (Econst_int (Int.repr 0) tint) tulong))
                (Ssequence
                  (Ssequence
                    (Sset _t'13
                      (Efield
                        (Ederef
                          (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                          (Tstruct _ProfilerFrameData noattr)) _numSoundTimes
                        tshort))
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                          (Tstruct _ProfilerFrameData noattr)) _numSoundTimes
                        tshort)
                      (Ebinop Oand (Etempvar _t'13 tshort)
                        (Econst_int (Int.repr 65534) tint) tint)))
                  (Ssequence
                    (Ssequence
                      (Sset _i (Econst_int (Int.repr 0) tint))
                      (Sloop
                        (Ssequence
                          (Ssequence
                            (Sset _t'12
                              (Efield
                                (Ederef
                                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                  (Tstruct _ProfilerFrameData noattr))
                                _numSoundTimes tshort))
                            (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                           (Etempvar _t'12 tshort) tint)
                              Sskip
                              Sbreak))
                          (Ssequence
                            (Ssequence
                              (Sset _t'10
                                (Ederef
                                  (Ebinop Oadd
                                    (Efield
                                      (Ederef
                                        (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                        (Tstruct _ProfilerFrameData noattr))
                                      _soundTimes (tarray tulong 8))
                                    (Ebinop Oadd (Etempvar _i tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    (tptr tulong)) tulong))
                              (Ssequence
                                (Sset _t'11
                                  (Ederef
                                    (Ebinop Oadd
                                      (Efield
                                        (Ederef
                                          (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                          (Tstruct _ProfilerFrameData noattr))
                                        _soundTimes (tarray tulong 8))
                                      (Etempvar _i tint) (tptr tulong))
                                    tulong))
                                (Sset _soundDuration
                                  (Ebinop Osub (Etempvar _t'10 tulong)
                                    (Etempvar _t'11 tulong) tulong))))
                            (Ssequence
                              (Sset _taskStart
                                (Ebinop Oadd (Etempvar _taskStart tulong)
                                  (Etempvar _soundDuration tulong) tulong))
                              (Ssequence
                                (Sset _t'6
                                  (Ederef
                                    (Ebinop Oadd
                                      (Efield
                                        (Ederef
                                          (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                          (Tstruct _ProfilerFrameData noattr))
                                        _soundTimes (tarray tulong 8))
                                      (Etempvar _i tint) (tptr tulong))
                                    tulong))
                                (Ssequence
                                  (Sset _t'7
                                    (Ederef
                                      (Ebinop Oadd
                                        (Efield
                                          (Ederef
                                            (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                            (Tstruct _ProfilerFrameData noattr))
                                          _gameTimes (tarray tulong 5))
                                        (Econst_int (Int.repr 1) tint)
                                        (tptr tulong)) tulong))
                                  (Sifthenelse (Ebinop Olt
                                                 (Etempvar _t'6 tulong)
                                                 (Etempvar _t'7 tulong) tint)
                                    (Sset _levelScriptDuration
                                      (Ebinop Osub
                                        (Etempvar _levelScriptDuration tulong)
                                        (Etempvar _soundDuration tulong)
                                        tulong))
                                    (Ssequence
                                      (Sset _t'8
                                        (Ederef
                                          (Ebinop Oadd
                                            (Efield
                                              (Ederef
                                                (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                                (Tstruct _ProfilerFrameData noattr))
                                              _soundTimes (tarray tulong 8))
                                            (Etempvar _i tint) (tptr tulong))
                                          tulong))
                                      (Ssequence
                                        (Sset _t'9
                                          (Ederef
                                            (Ebinop Oadd
                                              (Efield
                                                (Ederef
                                                  (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                                  (Tstruct _ProfilerFrameData noattr))
                                                _gameTimes (tarray tulong 5))
                                              (Econst_int (Int.repr 2) tint)
                                              (tptr tulong)) tulong))
                                        (Sifthenelse (Ebinop Olt
                                                       (Etempvar _t'8 tulong)
                                                       (Etempvar _t'9 tulong)
                                                       tint)
                                          (Sset _renderDuration
                                            (Ebinop Osub
                                              (Etempvar _renderDuration tulong)
                                              (Etempvar _soundDuration tulong)
                                              tulong))
                                          Sskip)))))))))
                        (Sset _i
                          (Ebinop Oadd (Etempvar _i tint)
                            (Econst_int (Int.repr 2) tint) tint))))
                    (Ssequence
                      (Ssequence
                        (Sset _t'5
                          (Efield
                            (Ederef
                              (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                              (Tstruct _ProfilerFrameData noattr))
                            _numSoundTimes tshort))
                        (Sassign
                          (Efield
                            (Ederef
                              (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                              (Tstruct _ProfilerFrameData noattr))
                            _numSoundTimes tshort)
                          (Ebinop Oand (Etempvar _t'5 tshort)
                            (Econst_int (Int.repr 65534) tint) tint)))
                      (Ssequence
                        (Ssequence
                          (Sset _i (Econst_int (Int.repr 0) tint))
                          (Sloop
                            (Ssequence
                              (Ssequence
                                (Sset _t'4
                                  (Efield
                                    (Ederef
                                      (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                      (Tstruct _ProfilerFrameData noattr))
                                    _numSoundTimes tshort))
                                (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                               (Etempvar _t'4 tshort) tint)
                                  Sskip
                                  Sbreak))
                              (Ssequence
                                (Sset _t'2
                                  (Ederef
                                    (Ebinop Oadd
                                      (Efield
                                        (Ederef
                                          (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                          (Tstruct _ProfilerFrameData noattr))
                                        _vblankTimes (tarray tulong 8))
                                      (Ebinop Oadd (Etempvar _i tint)
                                        (Econst_int (Int.repr 1) tint) tint)
                                      (tptr tulong)) tulong))
                                (Ssequence
                                  (Sset _t'3
                                    (Ederef
                                      (Ebinop Oadd
                                        (Efield
                                          (Ederef
                                            (Etempvar _profiler (tptr (Tstruct _ProfilerFrameData noattr)))
                                            (Tstruct _ProfilerFrameData noattr))
                                          _vblankTimes (tarray tulong 8))
                                        (Etempvar _i tint) (tptr tulong))
                                      tulong))
                                  (Sset _vblank
                                    (Ebinop Oadd (Etempvar _vblank tulong)
                                      (Ebinop Osub (Etempvar _t'2 tulong)
                                        (Etempvar _t'3 tulong) tulong)
                                      tulong)))))
                            (Sset _i
                              (Ebinop Oadd (Etempvar _i tint)
                                (Econst_int (Int.repr 2) tint) tint))))
                        (Ssequence
                          (Sset _clockStart
                            (Ecast (Econst_int (Int.repr 0) tint) tulong))
                          (Ssequence
                            (Scall None
                              (Evar _draw_profiler_bar (Tfunction
                                                         (tulong :: tulong ::
                                                          tulong :: tshort ::
                                                          tushort :: nil)
                                                         tvoid cc_default))
                              ((Econst_int (Int.repr 0) tint) ::
                               (Etempvar _clockStart tulong) ::
                               (Ebinop Oadd (Etempvar _clockStart tulong)
                                 (Etempvar _taskStart tulong) tulong) ::
                               (Econst_int (Int.repr 212) tint) ::
                               (Ebinop Oor
                                 (Ebinop Oor
                                   (Ebinop Oor
                                     (Ebinop Oand
                                       (Ebinop Oshl
                                         (Econst_int (Int.repr 255) tint)
                                         (Econst_int (Int.repr 8) tint) tint)
                                       (Econst_int (Int.repr 63488) tint)
                                       tint)
                                     (Ebinop Oand
                                       (Ebinop Oshl
                                         (Econst_int (Int.repr 40) tint)
                                         (Econst_int (Int.repr 3) tint) tint)
                                       (Econst_int (Int.repr 1984) tint)
                                       tint) tint)
                                   (Ebinop Oand
                                     (Ebinop Oshr
                                       (Econst_int (Int.repr 40) tint)
                                       (Econst_int (Int.repr 2) tint) tint)
                                     (Econst_int (Int.repr 62) tint) tint)
                                   tint)
                                 (Ebinop Oand (Econst_int (Int.repr 1) tint)
                                   (Econst_int (Int.repr 1) tint) tint) tint) ::
                               nil))
                            (Ssequence
                              (Sset _clockStart
                                (Ebinop Oadd (Etempvar _clockStart tulong)
                                  (Etempvar _taskStart tulong) tulong))
                              (Ssequence
                                (Scall None
                                  (Evar _draw_profiler_bar (Tfunction
                                                             (tulong ::
                                                              tulong ::
                                                              tulong ::
                                                              tshort ::
                                                              tushort :: nil)
                                                             tvoid
                                                             cc_default))
                                  ((Econst_int (Int.repr 0) tint) ::
                                   (Etempvar _clockStart tulong) ::
                                   (Ebinop Oadd (Etempvar _clockStart tulong)
                                     (Etempvar _levelScriptDuration tulong)
                                     tulong) ::
                                   (Econst_int (Int.repr 212) tint) ::
                                   (Ebinop Oor
                                     (Ebinop Oor
                                       (Ebinop Oor
                                         (Ebinop Oand
                                           (Ebinop Oshl
                                             (Econst_int (Int.repr 255) tint)
                                             (Econst_int (Int.repr 8) tint)
                                             tint)
                                           (Econst_int (Int.repr 63488) tint)
                                           tint)
                                         (Ebinop Oand
                                           (Ebinop Oshl
                                             (Econst_int (Int.repr 255) tint)
                                             (Econst_int (Int.repr 3) tint)
                                             tint)
                                           (Econst_int (Int.repr 1984) tint)
                                           tint) tint)
                                       (Ebinop Oand
                                         (Ebinop Oshr
                                           (Econst_int (Int.repr 40) tint)
                                           (Econst_int (Int.repr 2) tint)
                                           tint)
                                         (Econst_int (Int.repr 62) tint)
                                         tint) tint)
                                     (Ebinop Oand
                                       (Econst_int (Int.repr 1) tint)
                                       (Econst_int (Int.repr 1) tint) tint)
                                     tint) :: nil))
                                (Ssequence
                                  (Sset _clockStart
                                    (Ebinop Oadd
                                      (Etempvar _clockStart tulong)
                                      (Etempvar _levelScriptDuration tulong)
                                      tulong))
                                  (Ssequence
                                    (Scall None
                                      (Evar _draw_profiler_bar (Tfunction
                                                                 (tulong ::
                                                                  tulong ::
                                                                  tulong ::
                                                                  tshort ::
                                                                  tushort ::
                                                                  nil) tvoid
                                                                 cc_default))
                                      ((Econst_int (Int.repr 0) tint) ::
                                       (Etempvar _clockStart tulong) ::
                                       (Ebinop Oadd
                                         (Etempvar _clockStart tulong)
                                         (Etempvar _renderDuration tulong)
                                         tulong) ::
                                       (Econst_int (Int.repr 212) tint) ::
                                       (Ebinop Oor
                                         (Ebinop Oor
                                           (Ebinop Oor
                                             (Ebinop Oand
                                               (Ebinop Oshl
                                                 (Econst_int (Int.repr 255) tint)
                                                 (Econst_int (Int.repr 8) tint)
                                                 tint)
                                               (Econst_int (Int.repr 63488) tint)
                                               tint)
                                             (Ebinop Oand
                                               (Ebinop Oshl
                                                 (Econst_int (Int.repr 120) tint)
                                                 (Econst_int (Int.repr 3) tint)
                                                 tint)
                                               (Econst_int (Int.repr 1984) tint)
                                               tint) tint)
                                           (Ebinop Oand
                                             (Ebinop Oshr
                                               (Econst_int (Int.repr 40) tint)
                                               (Econst_int (Int.repr 2) tint)
                                               tint)
                                             (Econst_int (Int.repr 62) tint)
                                             tint) tint)
                                         (Ebinop Oand
                                           (Econst_int (Int.repr 1) tint)
                                           (Econst_int (Int.repr 1) tint)
                                           tint) tint) :: nil))
                                    (Ssequence
                                      (Scall None
                                        (Evar _draw_profiler_bar (Tfunction
                                                                   (tulong ::
                                                                    tulong ::
                                                                    tulong ::
                                                                    tshort ::
                                                                    tushort ::
                                                                    nil)
                                                                   tvoid
                                                                   cc_default))
                                        ((Econst_int (Int.repr 0) tint) ::
                                         (Econst_int (Int.repr 0) tint) ::
                                         (Etempvar _rdpDuration tulong) ::
                                         (Econst_int (Int.repr 216) tint) ::
                                         (Ebinop Oor
                                           (Ebinop Oor
                                             (Ebinop Oor
                                               (Ebinop Oand
                                                 (Ebinop Oshl
                                                   (Econst_int (Int.repr 255) tint)
                                                   (Econst_int (Int.repr 8) tint)
                                                   tint)
                                                 (Econst_int (Int.repr 63488) tint)
                                                 tint)
                                               (Ebinop Oand
                                                 (Ebinop Oshl
                                                   (Econst_int (Int.repr 120) tint)
                                                   (Econst_int (Int.repr 3) tint)
                                                   tint)
                                                 (Econst_int (Int.repr 1984) tint)
                                                 tint) tint)
                                             (Ebinop Oand
                                               (Ebinop Oshr
                                                 (Econst_int (Int.repr 40) tint)
                                                 (Econst_int (Int.repr 2) tint)
                                                 tint)
                                               (Econst_int (Int.repr 62) tint)
                                               tint) tint)
                                           (Ebinop Oand
                                             (Econst_int (Int.repr 1) tint)
                                             (Econst_int (Int.repr 1) tint)
                                             tint) tint) :: nil))
                                      (Ssequence
                                        (Scall None
                                          (Evar _draw_profiler_bar (Tfunction
                                                                    (tulong ::
                                                                    tulong ::
                                                                    tulong ::
                                                                    tshort ::
                                                                    tushort ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                          ((Econst_int (Int.repr 0) tint) ::
                                           (Econst_int (Int.repr 0) tint) ::
                                           (Etempvar _rspDuration tulong) ::
                                           (Econst_int (Int.repr 216) tint) ::
                                           (Ebinop Oor
                                             (Ebinop Oor
                                               (Ebinop Oor
                                                 (Ebinop Oand
                                                   (Ebinop Oshl
                                                     (Econst_int (Int.repr 255) tint)
                                                     (Econst_int (Int.repr 8) tint)
                                                     tint)
                                                   (Econst_int (Int.repr 63488) tint)
                                                   tint)
                                                 (Ebinop Oand
                                                   (Ebinop Oshl
                                                     (Econst_int (Int.repr 255) tint)
                                                     (Econst_int (Int.repr 3) tint)
                                                     tint)
                                                   (Econst_int (Int.repr 1984) tint)
                                                   tint) tint)
                                               (Ebinop Oand
                                                 (Ebinop Oshr
                                                   (Econst_int (Int.repr 40) tint)
                                                   (Econst_int (Int.repr 2) tint)
                                                   tint)
                                                 (Econst_int (Int.repr 62) tint)
                                                 tint) tint)
                                             (Ebinop Oand
                                               (Econst_int (Int.repr 1) tint)
                                               (Econst_int (Int.repr 1) tint)
                                               tint) tint) :: nil))
                                        (Ssequence
                                          (Scall None
                                            (Evar _draw_profiler_bar 
                                            (Tfunction
                                              (tulong :: tulong :: tulong ::
                                               tshort :: tushort :: nil)
                                              tvoid cc_default))
                                            ((Econst_int (Int.repr 0) tint) ::
                                             (Econst_int (Int.repr 0) tint) ::
                                             (Etempvar _vblank tulong) ::
                                             (Econst_int (Int.repr 216) tint) ::
                                             (Ebinop Oor
                                               (Ebinop Oor
                                                 (Ebinop Oor
                                                   (Ebinop Oand
                                                     (Ebinop Oshl
                                                       (Econst_int (Int.repr 255) tint)
                                                       (Econst_int (Int.repr 8) tint)
                                                       tint)
                                                     (Econst_int (Int.repr 63488) tint)
                                                     tint)
                                                   (Ebinop Oand
                                                     (Ebinop Oshl
                                                       (Econst_int (Int.repr 40) tint)
                                                       (Econst_int (Int.repr 3) tint)
                                                       tint)
                                                     (Econst_int (Int.repr 1984) tint)
                                                     tint) tint)
                                                 (Ebinop Oand
                                                   (Ebinop Oshr
                                                     (Econst_int (Int.repr 40) tint)
                                                     (Econst_int (Int.repr 2) tint)
                                                     tint)
                                                   (Econst_int (Int.repr 62) tint)
                                                   tint) tint)
                                               (Ebinop Oand
                                                 (Econst_int (Int.repr 1) tint)
                                                 (Econst_int (Int.repr 1) tint)
                                                 tint) tint) :: nil))
                                          (Scall None
                                            (Evar _draw_reference_profiler_bars 
                                            (Tfunction nil tvoid cc_default))
                                            nil))))))))))))))))))))))
|}.

Definition f_draw_profiler := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((_t'4, tshort) :: (_t'3, tushort) ::
               (_t'2, (tptr (Tstruct _Controller noattr))) ::
               (_t'1, tshort) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'2
      (Evar _gPlayer1Controller (tptr (Tstruct _Controller noattr))))
    (Ssequence
      (Sset _t'3
        (Efield
          (Ederef (Etempvar _t'2 (tptr (Tstruct _Controller noattr)))
            (Tstruct _Controller noattr)) _buttonPressed tushort))
      (Sifthenelse (Ebinop Oand (Etempvar _t'3 tushort)
                     (Econst_int (Int.repr 32) tint) tint)
        (Ssequence
          (Sset _t'4 (Evar _gProfilerMode tshort))
          (Sassign (Evar _gProfilerMode tshort)
            (Ebinop Oxor (Etempvar _t'4 tshort)
              (Econst_int (Int.repr 1) tint) tint)))
        Sskip)))
  (Ssequence
    (Sset _t'1 (Evar _gProfilerMode tshort))
    (Sifthenelse (Ebinop Oeq (Etempvar _t'1 tshort)
                   (Econst_int (Int.repr 0) tint) tint)
      (Scall None
        (Evar _draw_profiler_mode_0 (Tfunction nil tvoid cc_default)) nil)
      (Scall None
        (Evar _draw_profiler_mode_1 (Tfunction nil tvoid cc_default)) nil))))
|}.

Definition composites : list composite_definition :=
(Composite __292 Struct
   (Member_plain _flag tuchar :: Member_plain _v (tarray tuchar 3) :: nil)
   noattr ::
 Composite __333 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _par I32 Unsigned noattr 8 false ::
    Member_bitfield _len I32 Unsigned noattr 16 false ::
    Member_plain _addr tuint :: nil)
   noattr ::
 Composite __335 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad I32 Signed noattr 24 false ::
    Member_plain _tri (Tstruct __292 noattr) :: nil)
   noattr ::
 Composite __337 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad1 I32 Signed noattr 24 false ::
    Member_bitfield _pad2 I32 Signed noattr 24 false ::
    Member_bitfield _param I8 Unsigned noattr 8 false :: nil)
   noattr ::
 Composite __339 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad0 I32 Signed noattr 8 false ::
    Member_bitfield _mw_index I32 Signed noattr 8 false ::
    Member_bitfield _number I32 Signed noattr 8 false ::
    Member_bitfield _pad1 I32 Signed noattr 8 false ::
    Member_bitfield _base I32 Signed noattr 24 false :: nil)
   noattr ::
 Composite __341 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad0 I32 Signed noattr 8 false ::
    Member_bitfield _sft I32 Signed noattr 8 false ::
    Member_bitfield _len I32 Signed noattr 8 false ::
    Member_bitfield _data I32 Unsigned noattr 32 false :: nil)
   noattr ::
 Composite __343 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad0 I32 Signed noattr 8 false ::
    Member_bitfield _sft I32 Signed noattr 8 false ::
    Member_bitfield _len I32 Signed noattr 8 false ::
    Member_bitfield _data I32 Unsigned noattr 32 false :: nil)
   noattr ::
 Composite __345 Struct
   (Member_plain _cmd tuchar :: Member_plain _lodscale tuchar ::
    Member_plain _tile tuchar :: Member_plain _on tuchar ::
    Member_plain _s tushort :: Member_plain _t tushort :: nil)
   noattr ::
 Composite __347 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad I32 Signed noattr 24 false ::
    Member_plain _line (Tstruct __292 noattr) :: nil)
   noattr ::
 Composite __349 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad1 I32 Signed noattr 24 false ::
    Member_plain _pad2 tshort :: Member_plain _scale tshort :: nil)
   noattr ::
 Composite __351 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _fmt I32 Unsigned noattr 3 false ::
    Member_bitfield _siz I32 Unsigned noattr 2 false ::
    Member_bitfield _pad I32 Unsigned noattr 7 false ::
    Member_bitfield _wd I32 Unsigned noattr 12 false ::
    Member_plain _dram tuint :: nil)
   noattr ::
 Composite __353 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _muxs0 I32 Unsigned noattr 24 false ::
    Member_bitfield _muxs1 I32 Unsigned noattr 32 false :: nil)
   noattr ::
 Composite __355 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_plain _pad tuchar :: Member_plain _prim_min_level tuchar ::
    Member_plain _prim_level tuchar :: Member_plain _color tuint :: nil)
   noattr ::
 Composite __357 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _x0 I32 Signed noattr 10 false ::
    Member_bitfield _x0frac I32 Signed noattr 2 false ::
    Member_bitfield _y0 I32 Signed noattr 10 false ::
    Member_bitfield _y0frac I32 Signed noattr 2 false ::
    Member_bitfield _pad I32 Unsigned noattr 8 false ::
    Member_bitfield _x1 I32 Signed noattr 10 false ::
    Member_bitfield _x1frac I32 Signed noattr 2 false ::
    Member_bitfield _y1 I32 Signed noattr 10 false ::
    Member_bitfield _y1frac I32 Signed noattr 2 false :: nil)
   noattr ::
 Composite __359 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _fmt I32 Unsigned noattr 3 false ::
    Member_bitfield _siz I32 Unsigned noattr 2 false ::
    Member_bitfield _pad0 I32 Unsigned noattr 1 false ::
    Member_bitfield _line I32 Unsigned noattr 9 false ::
    Member_bitfield _tmem I32 Unsigned noattr 9 false ::
    Member_bitfield _pad1 I32 Unsigned noattr 5 false ::
    Member_bitfield _tile I32 Unsigned noattr 3 false ::
    Member_bitfield _palette I32 Unsigned noattr 4 false ::
    Member_bitfield _ct I32 Unsigned noattr 1 false ::
    Member_bitfield _mt I32 Unsigned noattr 1 false ::
    Member_bitfield _maskt I32 Unsigned noattr 4 false ::
    Member_bitfield _shiftt I32 Unsigned noattr 4 false ::
    Member_bitfield _cs I32 Unsigned noattr 1 false ::
    Member_bitfield _ms I32 Unsigned noattr 1 false ::
    Member_bitfield _masks I32 Unsigned noattr 4 false ::
    Member_bitfield _shifts I32 Unsigned noattr 4 false :: nil)
   noattr ::
 Composite __361 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _sl I32 Unsigned noattr 12 false ::
    Member_bitfield _tl I32 Unsigned noattr 12 false ::
    Member_bitfield _pad I32 Signed noattr 5 false ::
    Member_bitfield _tile I32 Unsigned noattr 3 false ::
    Member_bitfield _sh I32 Unsigned noattr 12 false ::
    Member_bitfield _th I32 Unsigned noattr 12 false :: nil)
   noattr ::
 Composite __370 Struct
   (Member_plain _w0 tuint :: Member_plain _w1 tuint :: nil)
   noattr ::
 Composite __372 Union
   (Member_plain _words (Tstruct __370 noattr) ::
    Member_plain _dma (Tstruct __333 noattr) ::
    Member_plain _tri (Tstruct __335 noattr) ::
    Member_plain _line (Tstruct __347 noattr) ::
    Member_plain _popmtx (Tstruct __337 noattr) ::
    Member_plain _segment (Tstruct __339 noattr) ::
    Member_plain _setothermodeH (Tstruct __343 noattr) ::
    Member_plain _setothermodeL (Tstruct __341 noattr) ::
    Member_plain _texture (Tstruct __345 noattr) ::
    Member_plain _perspnorm (Tstruct __349 noattr) ::
    Member_plain _setimg (Tstruct __351 noattr) ::
    Member_plain _setcombine (Tstruct __353 noattr) ::
    Member_plain _setcolor (Tstruct __355 noattr) ::
    Member_plain _fillrect (Tstruct __357 noattr) ::
    Member_plain _settile (Tstruct __359 noattr) ::
    Member_plain _loadtile (Tstruct __361 noattr) ::
    Member_plain _settilesize (Tstruct __361 noattr) ::
    Member_plain _loadtlut (Tstruct __361 noattr) ::
    Member_plain _force_structure_alignment tlong :: nil)
   noattr ::
 Composite __409 Struct
   (Member_plain _type tushort :: Member_plain _status tuchar ::
    Member_plain _errnum tuchar :: nil)
   noattr ::
 Composite __411 Struct
   (Member_plain _button tushort :: Member_plain _stick_x tschar ::
    Member_plain _stick_y tschar :: Member_plain _errnum tuchar :: nil)
   noattr ::
 Composite _Controller Struct
   (Member_plain _rawStickX tshort :: Member_plain _rawStickY tshort ::
    Member_plain _stickX tfloat :: Member_plain _stickY tfloat ::
    Member_plain _stickMag tfloat :: Member_plain _buttonDown tushort ::
    Member_plain _buttonPressed tushort ::
    Member_plain _statusData (tptr (Tstruct __409 noattr)) ::
    Member_plain _controllerData (tptr (Tstruct __411 noattr)) :: nil)
   noattr ::
 Composite _ProfilerFrameData Struct
   (Member_plain _numSoundTimes tshort ::
    Member_plain _numVblankTimes tshort ::
    Member_plain _gameTimes (tarray tulong 5) ::
    Member_plain _gfxTimes (tarray tulong 3) ::
    Member_plain _soundTimes (tarray tulong 8) ::
    Member_plain _vblankTimes (tarray tulong 8) :: nil)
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
 (_osGetTime,
   Gfun(External (EF_external "osGetTime"
                   (mksignature nil AST.Xlong cc_default)) nil tulong
     cc_default)) :: (_osClockRate, Gvar v_osClockRate) ::
 (_gDisplayListHead, Gvar v_gDisplayListHead) ::
 (_gPlayer1Controller, Gvar v_gPlayer1Controller) ::
 (_gProfilerMode, Gvar v_gProfilerMode) ::
 (_gCurrentFrameIndex1, Gvar v_gCurrentFrameIndex1) ::
 (_gCurrentFrameIndex2, Gvar v_gCurrentFrameIndex2) ::
 (_gProfilerFrameData, Gvar v_gProfilerFrameData) ::
 (_profiler_log_thread5_time, Gfun(Internal f_profiler_log_thread5_time)) ::
 (_profiler_log_thread4_time, Gfun(Internal f_profiler_log_thread4_time)) ::
 (_profiler_log_gfx_time, Gfun(Internal f_profiler_log_gfx_time)) ::
 (_profiler_log_vblank_time, Gfun(Internal f_profiler_log_vblank_time)) ::
 (_draw_profiler_bar, Gfun(Internal f_draw_profiler_bar)) ::
 (_draw_reference_profiler_bars, Gfun(Internal f_draw_reference_profiler_bars)) ::
 (_draw_profiler_mode_1, Gfun(Internal f_draw_profiler_mode_1)) ::
 (_draw_profiler_mode_0, Gfun(Internal f_draw_profiler_mode_0)) ::
 (_draw_profiler, Gfun(Internal f_draw_profiler)) :: nil).

Definition public_idents : list ident :=
(_draw_profiler :: _draw_profiler_mode_0 :: _draw_profiler_mode_1 ::
 _draw_reference_profiler_bars :: _draw_profiler_bar ::
 _profiler_log_vblank_time :: _profiler_log_gfx_time ::
 _profiler_log_thread4_time :: _profiler_log_thread5_time ::
 _gProfilerFrameData :: _gCurrentFrameIndex2 :: _gCurrentFrameIndex1 ::
 _gProfilerMode :: _gPlayer1Controller :: _gDisplayListHead ::
 _osClockRate :: _osGetTime :: ___builtin_debug ::
 ___builtin_sync_fetch_and_add :: ___builtin_atomic_compare_exchange ::
 ___builtin_atomic_load :: ___builtin_atomic_exchange :: ___builtin_nop ::
 ___builtin_bsel :: ___builtin_uisel64 :: ___builtin_isel64 ::
 ___builtin_uisel :: ___builtin_isel :: ___builtin_return_address ::
 ___builtin_call_frame :: ___builtin_mr :: ___builtin_set_spr64 ::
 ___builtin_get_spr64 :: ___builtin_set_spr :: ___builtin_get_spr ::
 ___builtin_dcbz :: ___builtin_icbtls :: ___builtin_dcbtls ::
 ___builtin_prefetch :: ___builtin_icbi :: ___builtin_dcbi ::
 ___builtin_dcbf :: ___builtin_trap :: ___builtin_mbar ::
 ___builtin_lwsync :: ___builtin_isync :: ___builtin_sync ::
 ___builtin_eieio :: ___builtin_write64_reversed ::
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


