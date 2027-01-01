(* ======================================================================
   GENERATED FILE -- DO NOT EDIT.
   Produced by: pipeline/clightgen.sh
   From source: vendor/sm64/src/game/geo_misc.c
   clightgen:   The CompCert CompCert AST generator, version 3.15
   Flags:       -normalize -nostdinc -fstruct-passing -Ivendor/sm64/include -Ivendor/sm64/build/us -Ivendor/sm64/build/us/include -Ivendor/sm64/src -Ivendor/sm64 -Ivendor/sm64/include/libc -DVERSION_US=1 -DF3DEX_GBI_2=1 -DF3DEX_GBI_SHARED=1 -D_FINALROM=1 -DTARGET_N64=1 -DNON_MATCHING=1 -DAVOID_UB=1 -D_LANGUAGE_C=1 -include pipeline/proof_n64.h (+ __stringlit_ -> __stringlit_geo_misc_)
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
  Definition source_file := "vendor/sm64/src/game/geo_misc.c".
  Definition normalized := true.
End Info.

Definition _AnimInfo : ident := $"AnimInfo".
Definition _Animation : ident := $"Animation".
Definition _ChainSegment : ident := $"ChainSegment".
Definition _FnGraphNode : ident := $"FnGraphNode".
Definition _GraphNode : ident := $"GraphNode".
Definition _GraphNodeGenerated : ident := $"GraphNodeGenerated".
Definition _GraphNodeObject : ident := $"GraphNodeObject".
Definition _HudDisplay : ident := $"HudDisplay".
Definition _Object : ident := $"Object".
Definition _ObjectNode : ident := $"ObjectNode".
Definition _SpawnInfo : ident := $"SpawnInfo".
Definition _Surface : ident := $"Surface".
Definition _Waypoint : ident := $"Waypoint".
Definition __459 : ident := $"_anon_c9b4bb0e4774".
Definition __461 : ident := $"_anon_e8b0a4cbb468".
Definition __463 : ident := $"_anon_3c05f577debd".
Definition __469 : ident := $"_anon_492449ad5917".
Definition __510 : ident := $"_anon_b68c7cd607b8".
Definition __512 : ident := $"_anon_cc23475d879a".
Definition __514 : ident := $"_anon_582ea1ea7a16".
Definition __516 : ident := $"_anon_1f056269c846".
Definition __518 : ident := $"_anon_e728cafb3139_0".
Definition __520 : ident := $"_anon_e728cafb3139_1".
Definition __522 : ident := $"_anon_082533b0d3da".
Definition __524 : ident := $"_anon_326d1d817e71".
Definition __526 : ident := $"_anon_93f6c6d42751".
Definition __528 : ident := $"_anon_7fe8a69a4b23".
Definition __530 : ident := $"_anon_4f0efebcc12b".
Definition __532 : ident := $"_anon_aa3f148f9bf1".
Definition __534 : ident := $"_anon_336f2d3e0b53".
Definition __536 : ident := $"_anon_5b5ce0cbc558".
Definition __538 : ident := $"_anon_f17a035c1639".
Definition __547 : ident := $"_anon_50f496f0a47e".
Definition __549 : ident := $"_anon_56e646c222b2".
Definition __764 : ident := $"_anon_2a845cdd6eb9".
Definition __769 : ident := $"_anon_7dce1c6c6ad3".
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
Definition __g__2 : ident := $"_g__2".
Definition __g__3 : ident := $"_g__3".
Definition __g__4 : ident := $"_g__4".
Definition __g__5 : ident := $"_g__5".
Definition __g__6 : ident := $"_g__6".
Definition _a : ident := $"a".
Definition _activeAreaIndex : ident := $"activeAreaIndex".
Definition _activeFlags : ident := $"activeFlags".
Definition _addr : ident := $"addr".
Definition _alloc_display_list : ident := $"alloc_display_list".
Definition _angle : ident := $"angle".
Definition _animAccel : ident := $"animAccel".
Definition _animFrame : ident := $"animFrame".
Definition _animFrameAccelAssist : ident := $"animFrameAccelAssist".
Definition _animID : ident := $"animID".
Definition _animInfo : ident := $"animInfo".
Definition _animTimer : ident := $"animTimer".
Definition _animYTrans : ident := $"animYTrans".
Definition _animYTransDivisor : ident := $"animYTransDivisor".
Definition _areaIndex : ident := $"areaIndex".
Definition _asAnims : ident := $"asAnims".
Definition _asChainSegment : ident := $"asChainSegment".
Definition _asConstVoidPtr : ident := $"asConstVoidPtr".
Definition _asF32 : ident := $"asF32".
Definition _asObject : ident := $"asObject".
Definition _asS16 : ident := $"asS16".
Definition _asS16P : ident := $"asS16P".
Definition _asS32 : ident := $"asS32".
Definition _asS32P : ident := $"asS32P".
Definition _asSurface : ident := $"asSurface".
Definition _asU32 : ident := $"asU32".
Definition _asVoidPtr : ident := $"asVoidPtr".
Definition _asWaypoint : ident := $"asWaypoint".
Definition _b : ident := $"b".
Definition _base : ident := $"base".
Definition _behavior : ident := $"behavior".
Definition _behaviorArg : ident := $"behaviorArg".
Definition _behaviorScript : ident := $"behaviorScript".
Definition _bhvDelayTimer : ident := $"bhvDelayTimer".
Definition _bhvStack : ident := $"bhvStack".
Definition _bhvStackIndex : ident := $"bhvStackIndex".
Definition _callContext : ident := $"callContext".
Definition _cameraToObject : ident := $"cameraToObject".
Definition _children : ident := $"children".
Definition _cmd : ident := $"cmd".
Definition _cn : ident := $"cn".
Definition _coins : ident := $"coins".
Definition _col : ident := $"col".
Definition _collidedObjInteractTypes : ident := $"collidedObjInteractTypes".
Definition _collidedObjs : ident := $"collidedObjs".
Definition _collisionData : ident := $"collisionData".
Definition _color : ident := $"color".
Definition _cs : ident := $"cs".
Definition _ct : ident := $"ct".
Definition _curAnim : ident := $"curAnim".
Definition _curBhvCommand : ident := $"curBhvCommand".
Definition _curGraphNodeObject : ident := $"curGraphNodeObject".
Definition _data : ident := $"data".
Definition _displayList : ident := $"displayList".
Definition _displayListHead : ident := $"displayListHead".
Definition _dl_cake_end_screen : ident := $"dl_cake_end_screen".
Definition _dl_castle_lobby_wing_cap_light : ident := $"dl_castle_lobby_wing_cap_light".
Definition _dl_flying_carpet_begin : ident := $"dl_flying_carpet_begin".
Definition _dl_flying_carpet_end : ident := $"dl_flying_carpet_end".
Definition _dl_flying_carpet_model_half : ident := $"dl_flying_carpet_model_half".
Definition _dl_proj_mtx_fullscreen : ident := $"dl_proj_mtx_fullscreen".
Definition _dma : ident := $"dma".
Definition _dram : ident := $"dram".
Definition _fillrect : ident := $"fillrect".
Definition _flag : ident := $"flag".
Definition _flags : ident := $"flags".
Definition _flying_carpet_static_vertex_data : ident := $"flying_carpet_static_vertex_data".
Definition _fmt : ident := $"fmt".
Definition _fnNode : ident := $"fnNode".
Definition _force : ident := $"force".
Definition _force_structure_alignment : ident := $"force_structure_alignment".
Definition _func : ident := $"func".
Definition _g : ident := $"g".
Definition _gAreaUpdateCounter : ident := $"gAreaUpdateCounter".
Definition _gCurGraphNodeObject : ident := $"gCurGraphNodeObject".
Definition _gFlyingCarpetState : ident := $"gFlyingCarpetState".
Definition _gHudDisplay : ident := $"gHudDisplay".
Definition _gMarioObject : ident := $"gMarioObject".
Definition _gSineTable : ident := $"gSineTable".
Definition _generatedNode : ident := $"generatedNode".
Definition _geo_exec_cake_end_screen : ident := $"geo_exec_cake_end_screen".
Definition _geo_exec_flying_carpet_create : ident := $"geo_exec_flying_carpet_create".
Definition _geo_exec_flying_carpet_timer_update : ident := $"geo_exec_flying_carpet_timer_update".
Definition _geo_exec_inside_castle_light : ident := $"geo_exec_inside_castle_light".
Definition _gfx : ident := $"gfx".
Definition _header : ident := $"header".
Definition _hitboxDownOffset : ident := $"hitboxDownOffset".
Definition _hitboxHeight : ident := $"hitboxHeight".
Definition _hitboxRadius : ident := $"hitboxRadius".
Definition _hurtboxHeight : ident := $"hurtboxHeight".
Definition _hurtboxRadius : ident := $"hurtboxRadius".
Definition _index : ident := $"index".
Definition _keys : ident := $"keys".
Definition _len : ident := $"len".
Definition _length : ident := $"length".
Definition _line : ident := $"line".
Definition _lives : ident := $"lives".
Definition _loadtile : ident := $"loadtile".
Definition _loadtlut : ident := $"loadtlut".
Definition _lodscale : ident := $"lodscale".
Definition _loopEnd : ident := $"loopEnd".
Definition _loopStart : ident := $"loopStart".
Definition _lowerY : ident := $"lowerY".
Definition _main : ident := $"main".
Definition _make_vertex : ident := $"make_vertex".
Definition _masks : ident := $"masks".
Definition _maskt : ident := $"maskt".
Definition _model : ident := $"model".
Definition _ms : ident := $"ms".
Definition _mt : ident := $"mt".
Definition _mtx : ident := $"mtx".
Definition _muxs0 : ident := $"muxs0".
Definition _muxs1 : ident := $"muxs1".
Definition _mw_index : ident := $"mw_index".
Definition _n : ident := $"n".
Definition _next : ident := $"next".
Definition _node : ident := $"node".
Definition _normal : ident := $"normal".
Definition _num : ident := $"num".
Definition _numCollidedObjs : ident := $"numCollidedObjs".
Definition _number : ident := $"number".
Definition _ob : ident := $"ob".
Definition _object : ident := $"object".
Definition _on : ident := $"on".
Definition _originOffset : ident := $"originOffset".
Definition _pad : ident := $"pad".
Definition _pad0 : ident := $"pad0".
Definition _pad1 : ident := $"pad1".
Definition _pad2 : ident := $"pad2".
Definition _palette : ident := $"palette".
Definition _par : ident := $"par".
Definition _param : ident := $"param".
Definition _parameter : ident := $"parameter".
Definition _parent : ident := $"parent".
Definition _parentObj : ident := $"parentObj".
Definition _perspnorm : ident := $"perspnorm".
Definition _platform : ident := $"platform".
Definition _popmtx : ident := $"popmtx".
Definition _pos : ident := $"pos".
Definition _prev : ident := $"prev".
Definition _prevObj : ident := $"prevObj".
Definition _prim_level : ident := $"prim_level".
Definition _prim_min_level : ident := $"prim_min_level".
Definition _r : ident := $"r".
Definition _rawData : ident := $"rawData".
Definition _respawnInfo : ident := $"respawnInfo".
Definition _respawnInfoType : ident := $"respawnInfoType".
Definition _room : ident := $"room".
Definition _round_float : ident := $"round_float".
Definition _row : ident := $"row".
Definition _s : ident := $"s".
Definition _sCurAreaTimer : ident := $"sCurAreaTimer".
Definition _sFlyingCarpetRippleTimer : ident := $"sFlyingCarpetRippleTimer".
Definition _sPrevAreaTimer : ident := $"sPrevAreaTimer".
Definition _save_file_get_flags : ident := $"save_file_get_flags".
Definition _scale : ident := $"scale".
Definition _segment : ident := $"segment".
Definition _segmented_to_virtual : ident := $"segmented_to_virtual".
Definition _setcolor : ident := $"setcolor".
Definition _setcombine : ident := $"setcombine".
Definition _setimg : ident := $"setimg".
Definition _setothermodeH : ident := $"setothermodeH".
Definition _setothermodeL : ident := $"setothermodeL".
Definition _settile : ident := $"settile".
Definition _settilesize : ident := $"settilesize".
Definition _sft : ident := $"sft".
Definition _sh : ident := $"sh".
Definition _sharedChild : ident := $"sharedChild".
Definition _shifts : ident := $"shifts".
Definition _shiftt : ident := $"shiftt".
Definition _siz : ident := $"siz".
Definition _sl : ident := $"sl".
Definition _sp64 : ident := $"sp64".
Definition _stars : ident := $"stars".
Definition _startAngle : ident := $"startAngle".
Definition _startFrame : ident := $"startFrame".
Definition _startPos : ident := $"startPos".
Definition _t : ident := $"t".
Definition _tc : ident := $"tc".
Definition _texture : ident := $"texture".
Definition _th : ident := $"th".
Definition _throwMatrix : ident := $"throwMatrix".
Definition _tile : ident := $"tile".
Definition _timer : ident := $"timer".
Definition _tl : ident := $"tl".
Definition _tmem : ident := $"tmem".
Definition _transform : ident := $"transform".
Definition _tri : ident := $"tri".
Definition _tx : ident := $"tx".
Definition _ty : ident := $"ty".
Definition _type : ident := $"type".
Definition _unk4C : ident := $"unk4C".
Definition _unused1 : ident := $"unused1".
Definition _unused2 : ident := $"unused2".
Definition _unusedBoneCount : ident := $"unusedBoneCount".
Definition _upperY : ident := $"upperY".
Definition _v : ident := $"v".
Definition _values : ident := $"values".
Definition _vertex1 : ident := $"vertex1".
Definition _vertex2 : ident := $"vertex2".
Definition _vertex3 : ident := $"vertex3".
Definition _verts : ident := $"verts".
Definition _vtx : ident := $"vtx".
Definition _w0 : ident := $"w0".
Definition _w1 : ident := $"w1".
Definition _wd : ident := $"wd".
Definition _wedges : ident := $"wedges".
Definition _words : ident := $"words".
Definition _x : ident := $"x".
Definition _x0 : ident := $"x0".
Definition _x0frac : ident := $"x0frac".
Definition _x1 : ident := $"x1".
Definition _x1frac : ident := $"x1frac".
Definition _y : ident := $"y".
Definition _y0 : ident := $"y0".
Definition _y0frac : ident := $"y0frac".
Definition _y1 : ident := $"y1".
Definition _y1frac : ident := $"y1frac".
Definition _z : ident := $"z".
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
Definition _t'3 : ident := 130%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition v_gSineTable := {|
  gvar_info := (tarray tfloat 5120);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gHudDisplay := {|
  gvar_info := (Tstruct _HudDisplay noattr);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_dl_castle_lobby_wing_cap_light := {|
  gvar_info := (tarray (Tunion __549 noattr) 0);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_dl_cake_end_screen := {|
  gvar_info := (tarray (Tunion __549 noattr) 0);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_dl_flying_carpet_begin := {|
  gvar_info := (tarray (Tunion __549 noattr) 0);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_dl_flying_carpet_model_half := {|
  gvar_info := (tarray (Tunion __549 noattr) 0);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_dl_flying_carpet_end := {|
  gvar_info := (tarray (Tunion __549 noattr) 0);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_gMarioObject := {|
  gvar_info := (tptr (Tstruct _Object noattr));
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gCurGraphNodeObject := {|
  gvar_info := (tptr (Tstruct _GraphNodeObject noattr));
  gvar_init := (Init_space 4 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gAreaUpdateCounter := {|
  gvar_info := tushort;
  gvar_init := (Init_space 2 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_dl_proj_mtx_fullscreen := {|
  gvar_info := (tarray (Tunion $"_anon_131e7c54ee22" noattr) 7);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_flying_carpet_static_vertex_data := {|
  gvar_info := (tarray tshort 21);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_sCurAreaTimer := {|
  gvar_info := tshort;
  gvar_init := (Init_int16 (Int.repr 1) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_sPrevAreaTimer := {|
  gvar_info := tshort;
  gvar_init := (Init_int16 (Int.repr 0) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_sFlyingCarpetRippleTimer := {|
  gvar_info := tshort;
  gvar_init := (Init_int16 (Int.repr 0) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gFlyingCarpetState := {|
  gvar_info := tschar;
  gvar_init := (Init_space 1 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition f_make_vertex := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_vtx, (tptr (Tunion __463 noattr))) :: (_n, tint) ::
                (_x, tshort) :: (_y, tshort) :: (_z, tshort) ::
                (_tx, tshort) :: (_ty, tshort) :: (_r, tuchar) ::
                (_g, tuchar) :: (_b, tuchar) :: (_a, tuchar) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign
    (Ederef
      (Ebinop Oadd
        (Efield
          (Efield
            (Ederef
              (Ebinop Oadd (Etempvar _vtx (tptr (Tunion __463 noattr)))
                (Etempvar _n tint) (tptr (Tunion __463 noattr)))
              (Tunion __463 noattr)) _v (Tstruct __459 noattr)) _ob
          (tarray tshort 3)) (Econst_int (Int.repr 0) tint) (tptr tshort))
      tshort) (Etempvar _x tshort))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd
          (Efield
            (Efield
              (Ederef
                (Ebinop Oadd (Etempvar _vtx (tptr (Tunion __463 noattr)))
                  (Etempvar _n tint) (tptr (Tunion __463 noattr)))
                (Tunion __463 noattr)) _v (Tstruct __459 noattr)) _ob
            (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort))
        tshort) (Etempvar _y tshort))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd
            (Efield
              (Efield
                (Ederef
                  (Ebinop Oadd (Etempvar _vtx (tptr (Tunion __463 noattr)))
                    (Etempvar _n tint) (tptr (Tunion __463 noattr)))
                  (Tunion __463 noattr)) _v (Tstruct __459 noattr)) _ob
              (tarray tshort 3)) (Econst_int (Int.repr 2) tint)
            (tptr tshort)) tshort) (Etempvar _z tshort))
      (Ssequence
        (Sassign
          (Efield
            (Efield
              (Ederef
                (Ebinop Oadd (Etempvar _vtx (tptr (Tunion __463 noattr)))
                  (Etempvar _n tint) (tptr (Tunion __463 noattr)))
                (Tunion __463 noattr)) _v (Tstruct __459 noattr)) _flag
            tushort) (Econst_int (Int.repr 0) tint))
        (Ssequence
          (Sassign
            (Ederef
              (Ebinop Oadd
                (Efield
                  (Efield
                    (Ederef
                      (Ebinop Oadd
                        (Etempvar _vtx (tptr (Tunion __463 noattr)))
                        (Etempvar _n tint) (tptr (Tunion __463 noattr)))
                      (Tunion __463 noattr)) _v (Tstruct __459 noattr)) _tc
                  (tarray tshort 2)) (Econst_int (Int.repr 0) tint)
                (tptr tshort)) tshort) (Etempvar _tx tshort))
          (Ssequence
            (Sassign
              (Ederef
                (Ebinop Oadd
                  (Efield
                    (Efield
                      (Ederef
                        (Ebinop Oadd
                          (Etempvar _vtx (tptr (Tunion __463 noattr)))
                          (Etempvar _n tint) (tptr (Tunion __463 noattr)))
                        (Tunion __463 noattr)) _v (Tstruct __459 noattr)) _tc
                    (tarray tshort 2)) (Econst_int (Int.repr 1) tint)
                  (tptr tshort)) tshort) (Etempvar _ty tshort))
            (Ssequence
              (Sassign
                (Ederef
                  (Ebinop Oadd
                    (Efield
                      (Efield
                        (Ederef
                          (Ebinop Oadd
                            (Etempvar _vtx (tptr (Tunion __463 noattr)))
                            (Etempvar _n tint) (tptr (Tunion __463 noattr)))
                          (Tunion __463 noattr)) _v (Tstruct __459 noattr))
                      _cn (tarray tuchar 4)) (Econst_int (Int.repr 0) tint)
                    (tptr tuchar)) tuchar) (Etempvar _r tuchar))
              (Ssequence
                (Sassign
                  (Ederef
                    (Ebinop Oadd
                      (Efield
                        (Efield
                          (Ederef
                            (Ebinop Oadd
                              (Etempvar _vtx (tptr (Tunion __463 noattr)))
                              (Etempvar _n tint)
                              (tptr (Tunion __463 noattr)))
                            (Tunion __463 noattr)) _v (Tstruct __459 noattr))
                        _cn (tarray tuchar 4)) (Econst_int (Int.repr 1) tint)
                      (tptr tuchar)) tuchar) (Etempvar _g tuchar))
                (Ssequence
                  (Sassign
                    (Ederef
                      (Ebinop Oadd
                        (Efield
                          (Efield
                            (Ederef
                              (Ebinop Oadd
                                (Etempvar _vtx (tptr (Tunion __463 noattr)))
                                (Etempvar _n tint)
                                (tptr (Tunion __463 noattr)))
                              (Tunion __463 noattr)) _v
                            (Tstruct __459 noattr)) _cn (tarray tuchar 4))
                        (Econst_int (Int.repr 2) tint) (tptr tuchar)) tuchar)
                    (Etempvar _b tuchar))
                  (Sassign
                    (Ederef
                      (Ebinop Oadd
                        (Efield
                          (Efield
                            (Ederef
                              (Ebinop Oadd
                                (Etempvar _vtx (tptr (Tunion __463 noattr)))
                                (Etempvar _n tint)
                                (tptr (Tunion __463 noattr)))
                              (Tunion __463 noattr)) _v
                            (Tstruct __459 noattr)) _cn (tarray tuchar 4))
                        (Econst_int (Int.repr 3) tint) (tptr tuchar)) tuchar)
                    (Etempvar _a tuchar)))))))))))
|}.

Definition f_round_float := {|
  fn_return := tshort;
  fn_callconv := cc_default;
  fn_params := ((_num, tfloat) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sifthenelse (Ebinop Oge (Etempvar _num tfloat)
               (Econst_float (Float.of_bits (Int64.repr 0)) tdouble) tint)
  (Sreturn (Some (Ebinop Oadd (Etempvar _num tfloat)
                   (Econst_float (Float.of_bits (Int64.repr 4602678819172646912)) tdouble)
                   tdouble)))
  (Sreturn (Some (Ebinop Osub (Etempvar _num tfloat)
                   (Econst_float (Float.of_bits (Int64.repr 4602678819172646912)) tdouble)
                   tdouble))))
|}.

Definition f_geo_exec_inside_castle_light := {|
  fn_return := (tptr (Tunion __549 noattr));
  fn_callconv := cc_default;
  fn_params := ((_callContext, tint) ::
                (_node, (tptr (Tstruct _GraphNode noattr))) ::
                (_mtx, (tptr tvoid)) :: nil);
  fn_vars := nil;
  fn_temps := ((_flags, tint) ::
               (_generatedNode, (tptr (Tstruct _GraphNodeGenerated noattr))) ::
               (_displayListHead, (tptr (Tunion __549 noattr))) ::
               (_displayList, (tptr (Tunion __549 noattr))) ::
               (__g, (tptr (Tunion __549 noattr))) ::
               (__g__1, (tptr (Tunion __549 noattr))) :: (_t'4, tint) ::
               (_t'3, (tptr (Tunion __549 noattr))) ::
               (_t'2, (tptr tvoid)) :: (_t'1, tuint) :: (_t'6, tshort) ::
               (_t'5, tshort) :: nil);
  fn_body :=
(Ssequence
  (Sset _displayListHead (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
  (Ssequence
    (Sset _displayList (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
    (Ssequence
      (Sifthenelse (Ebinop Oeq (Etempvar _callContext tint)
                     (Econst_int (Int.repr 1) tint) tint)
        (Ssequence
          (Ssequence
            (Scall (Some _t'1)
              (Evar _save_file_get_flags (Tfunction nil tuint cc_default))
              nil)
            (Sset _flags (Etempvar _t'1 tuint)))
          (Ssequence
            (Ssequence
              (Sset _t'6
                (Efield (Evar _gHudDisplay (Tstruct _HudDisplay noattr))
                  _stars tshort))
              (Sifthenelse (Ebinop Oge (Etempvar _t'6 tshort)
                             (Econst_int (Int.repr 10) tint) tint)
                (Sset _t'4
                  (Ecast
                    (Eunop Onotbool
                      (Ebinop Oand (Etempvar _flags tint)
                        (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                          (Econst_int (Int.repr 1) tint) tint) tint) tint)
                    tbool))
                (Sset _t'4 (Econst_int (Int.repr 0) tint))))
            (Sifthenelse (Etempvar _t'4 tint)
              (Ssequence
                (Ssequence
                  (Scall (Some _t'2)
                    (Evar _alloc_display_list (Tfunction (tuint :: nil)
                                                (tptr tvoid) cc_default))
                    ((Ebinop Omul (Econst_int (Int.repr 2) tint)
                       (Esizeof (Tunion __549 noattr) tuint) tuint) :: nil))
                  (Sset _displayList (Etempvar _t'2 (tptr tvoid))))
                (Ssequence
                  (Sifthenelse (Ebinop Oeq
                                 (Etempvar _displayList (tptr (Tunion __549 noattr)))
                                 (Ecast (Econst_int (Int.repr 0) tint)
                                   (tptr tvoid)) tint)
                    (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                                     (tptr tvoid))))
                    (Sset _displayListHead
                      (Etempvar _displayList (tptr (Tunion __549 noattr)))))
                  (Ssequence
                    (Sset _generatedNode
                      (Ecast
                        (Etempvar _node (tptr (Tstruct _GraphNode noattr)))
                        (tptr (Tstruct _GraphNodeGenerated noattr))))
                    (Ssequence
                      (Ssequence
                        (Sset _t'5
                          (Efield
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar _generatedNode (tptr (Tstruct _GraphNodeGenerated noattr)))
                                  (Tstruct _GraphNodeGenerated noattr))
                                _fnNode (Tstruct _FnGraphNode noattr)) _node
                              (Tstruct _GraphNode noattr)) _flags tshort))
                        (Sassign
                          (Efield
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar _generatedNode (tptr (Tstruct _GraphNodeGenerated noattr)))
                                  (Tstruct _GraphNodeGenerated noattr))
                                _fnNode (Tstruct _FnGraphNode noattr)) _node
                              (Tstruct _GraphNode noattr)) _flags tshort)
                          (Ebinop Oor
                            (Ebinop Oand (Etempvar _t'5 tshort)
                              (Econst_int (Int.repr 255) tint) tint)
                            (Econst_int (Int.repr 1280) tint) tint)))
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Sset _t'3
                                (Etempvar _displayListHead (tptr (Tunion __549 noattr))))
                              (Sset _displayListHead
                                (Ebinop Oadd
                                  (Etempvar _t'3 (tptr (Tunion __549 noattr)))
                                  (Econst_int (Int.repr 1) tint)
                                  (tptr (Tunion __549 noattr)))))
                            (Sset __g
                              (Ecast
                                (Etempvar _t'3 (tptr (Tunion __549 noattr)))
                                (tptr (Tunion __549 noattr)))))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar __g (tptr (Tunion __549 noattr)))
                                    (Tunion __549 noattr)) _words
                                  (Tstruct __547 noattr)) _w0 tuint)
                              (Ebinop Oor
                                (Ebinop Oor
                                  (Ecast
                                    (Ebinop Oshl
                                      (Ebinop Oand
                                        (Ecast
                                          (Econst_int (Int.repr 222) tint)
                                          tuint)
                                        (Ebinop Osub
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 1) tint)
                                            (Econst_int (Int.repr 8) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 24) tint) tuint)
                                    tuint)
                                  (Ecast
                                    (Ebinop Oshl
                                      (Ebinop Oand
                                        (Ecast (Econst_int (Int.repr 0) tint)
                                          tuint)
                                        (Ebinop Osub
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 1) tint)
                                            (Econst_int (Int.repr 8) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 16) tint) tuint)
                                    tuint) tuint)
                                (Ecast
                                  (Ebinop Oshl
                                    (Ebinop Oand
                                      (Ecast (Econst_int (Int.repr 0) tint)
                                        tuint)
                                      (Ebinop Osub
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 1) tint)
                                          (Econst_int (Int.repr 16) tint)
                                          tint)
                                        (Econst_int (Int.repr 1) tint) tint)
                                      tuint) (Econst_int (Int.repr 0) tint)
                                    tuint) tuint) tuint))
                            (Sassign
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar __g (tptr (Tunion __549 noattr)))
                                    (Tunion __549 noattr)) _words
                                  (Tstruct __547 noattr)) _w1 tuint)
                              (Ecast
                                (Evar _dl_castle_lobby_wing_cap_light (tarray (Tunion __549 noattr) 0))
                                tuint))))
                        (Ssequence
                          (Sset __g__1
                            (Ecast
                              (Etempvar _displayListHead (tptr (Tunion __549 noattr)))
                              (tptr (Tunion __549 noattr))))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar __g__1 (tptr (Tunion __549 noattr)))
                                    (Tunion __549 noattr)) _words
                                  (Tstruct __547 noattr)) _w0 tuint)
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast (Econst_int (Int.repr 223) tint)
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
                                    (Etempvar __g__1 (tptr (Tunion __549 noattr)))
                                    (Tunion __549 noattr)) _words
                                  (Tstruct __547 noattr)) _w1 tuint)
                              (Econst_int (Int.repr 0) tint)))))))))
              Sskip)))
        Sskip)
      (Sreturn (Some (Etempvar _displayList (tptr (Tunion __549 noattr))))))))
|}.

Definition f_geo_exec_flying_carpet_timer_update := {|
  fn_return := (tptr (Tunion __549 noattr));
  fn_callconv := cc_default;
  fn_params := ((_callContext, tint) ::
                (_node, (tptr (Tstruct _GraphNode noattr))) ::
                (_mtx, (tptr tvoid)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'7, tushort) :: (_t'6, tushort) :: (_t'5, tshort) ::
               (_t'4, tushort) :: (_t'3, tshort) :: (_t'2, tshort) ::
               (_t'1, tshort) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop One (Etempvar _callContext tint)
                 (Econst_int (Int.repr 1) tint) tint)
    (Ssequence
      (Sassign (Evar _sFlyingCarpetRippleTimer tshort)
        (Econst_int (Int.repr 0) tint))
      (Ssequence
        (Ssequence
          (Sset _t'7 (Evar _gAreaUpdateCounter tushort))
          (Sassign (Evar _sPrevAreaTimer tshort)
            (Ebinop Osub (Etempvar _t'7 tushort)
              (Econst_int (Int.repr 1) tint) tint)))
        (Ssequence
          (Ssequence
            (Sset _t'6 (Evar _gAreaUpdateCounter tushort))
            (Sassign (Evar _sCurAreaTimer tshort) (Etempvar _t'6 tushort)))
          (Sassign (Evar _gFlyingCarpetState tschar)
            (Econst_int (Int.repr 0) tint)))))
    (Ssequence
      (Ssequence
        (Sset _t'5 (Evar _sCurAreaTimer tshort))
        (Sassign (Evar _sPrevAreaTimer tshort) (Etempvar _t'5 tshort)))
      (Ssequence
        (Ssequence
          (Sset _t'4 (Evar _gAreaUpdateCounter tushort))
          (Sassign (Evar _sCurAreaTimer tshort) (Etempvar _t'4 tushort)))
        (Ssequence
          (Sset _t'1 (Evar _sPrevAreaTimer tshort))
          (Ssequence
            (Sset _t'2 (Evar _sCurAreaTimer tshort))
            (Sifthenelse (Ebinop One (Etempvar _t'1 tshort)
                           (Etempvar _t'2 tshort) tint)
              (Ssequence
                (Sset _t'3 (Evar _sFlyingCarpetRippleTimer tshort))
                (Sassign (Evar _sFlyingCarpetRippleTimer tshort)
                  (Ebinop Oadd (Etempvar _t'3 tshort)
                    (Econst_int (Int.repr 1024) tint) tint)))
              Sskip))))))
  (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))))
|}.

Definition f_geo_exec_flying_carpet_create := {|
  fn_return := (tptr (Tunion __549 noattr));
  fn_callconv := cc_default;
  fn_params := ((_callContext, tint) ::
                (_node, (tptr (Tstruct _GraphNode noattr))) ::
                (_mtx, (tptr tvoid)) :: nil);
  fn_vars := nil;
  fn_temps := ((_n, tshort) :: (_row, tshort) :: (_col, tshort) ::
               (_x, tshort) :: (_y, tshort) :: (_z, tshort) ::
               (_tx, tshort) :: (_ty, tshort) ::
               (_verts, (tptr (Tunion __463 noattr))) ::
               (_generatedNode, (tptr (Tstruct _GraphNodeGenerated noattr))) ::
               (_sp64, (tptr tshort)) ::
               (_displayList, (tptr (Tunion __549 noattr))) ::
               (_displayListHead, (tptr (Tunion __549 noattr))) ::
               (_curGraphNodeObject, (tptr (Tstruct _Object noattr))) ::
               (__g, (tptr (Tunion __549 noattr))) ::
               (__g__1, (tptr (Tunion __549 noattr))) ::
               (__g__2, (tptr (Tunion __549 noattr))) ::
               (__g__3, (tptr (Tunion __549 noattr))) ::
               (__g__4, (tptr (Tunion __549 noattr))) ::
               (__g__5, (tptr (Tunion __549 noattr))) ::
               (__g__6, (tptr (Tunion __549 noattr))) ::
               (_t'11, (tptr (Tunion __549 noattr))) ::
               (_t'10, (tptr (Tunion __549 noattr))) ::
               (_t'9, (tptr (Tunion __549 noattr))) ::
               (_t'8, (tptr (Tunion __549 noattr))) ::
               (_t'7, (tptr (Tunion __549 noattr))) ::
               (_t'6, (tptr (Tunion __549 noattr))) :: (_t'5, tshort) ::
               (_t'4, tint) :: (_t'3, (tptr tvoid)) ::
               (_t'2, (tptr tvoid)) :: (_t'1, (tptr tvoid)) ::
               (_t'22, tshort) :: (_t'21, tshort) :: (_t'20, tfloat) ::
               (_t'19, tshort) :: (_t'18, tshort) :: (_t'17, tshort) ::
               (_t'16, tshort) ::
               (_t'15, (tptr (Tstruct _GraphNodeObject noattr))) ::
               (_t'14, tfloat) :: (_t'13, (tptr (Tstruct _Object noattr))) ::
               (_t'12, (tptr (Tstruct _Object noattr))) :: nil);
  fn_body :=
(Ssequence
  (Sset _generatedNode
    (Ecast (Etempvar _node (tptr (Tstruct _GraphNode noattr)))
      (tptr (Tstruct _GraphNodeGenerated noattr))))
  (Ssequence
    (Ssequence
      (Scall (Some _t'1)
        (Evar _segmented_to_virtual (Tfunction ((tptr tvoid) :: nil)
                                      (tptr tvoid) cc_default))
        ((Eaddrof (Evar _flying_carpet_static_vertex_data (tarray tshort 21))
           (tptr (tarray tshort 21))) :: nil))
      (Sset _sp64 (Etempvar _t'1 (tptr tvoid))))
    (Ssequence
      (Sset _displayList (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
      (Ssequence
        (Sset _displayListHead
          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
        (Ssequence
          (Sifthenelse (Ebinop Oeq (Etempvar _callContext tint)
                         (Econst_int (Int.repr 1) tint) tint)
            (Ssequence
              (Ssequence
                (Scall (Some _t'2)
                  (Evar _alloc_display_list (Tfunction (tuint :: nil)
                                              (tptr tvoid) cc_default))
                  ((Ebinop Omul (Econst_int (Int.repr 21) tint)
                     (Esizeof (Tunion __463 noattr) tuint) tuint) :: nil))
                (Sset _verts (Etempvar _t'2 (tptr tvoid))))
              (Ssequence
                (Ssequence
                  (Scall (Some _t'3)
                    (Evar _alloc_display_list (Tfunction (tuint :: nil)
                                                (tptr tvoid) cc_default))
                    ((Ebinop Omul (Econst_int (Int.repr 7) tint)
                       (Esizeof (Tunion __549 noattr) tuint) tuint) :: nil))
                  (Sset _displayList (Etempvar _t'3 (tptr tvoid))))
                (Ssequence
                  (Sset _displayListHead
                    (Etempvar _displayList (tptr (Tunion __549 noattr))))
                  (Ssequence
                    (Ssequence
                      (Sifthenelse (Ebinop Oeq
                                     (Etempvar _verts (tptr (Tunion __463 noattr)))
                                     (Ecast (Econst_int (Int.repr 0) tint)
                                       (tptr tvoid)) tint)
                        (Sset _t'4 (Econst_int (Int.repr 1) tint))
                        (Sset _t'4
                          (Ecast
                            (Ebinop Oeq
                              (Etempvar _displayList (tptr (Tunion __549 noattr)))
                              (Ecast (Econst_int (Int.repr 0) tint)
                                (tptr tvoid)) tint) tbool)))
                      (Sifthenelse (Etempvar _t'4 tint)
                        (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                                         (tptr tvoid))))
                        Sskip))
                    (Ssequence
                      (Ssequence
                        (Sset _t'22
                          (Efield
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar _generatedNode (tptr (Tstruct _GraphNodeGenerated noattr)))
                                  (Tstruct _GraphNodeGenerated noattr))
                                _fnNode (Tstruct _FnGraphNode noattr)) _node
                              (Tstruct _GraphNode noattr)) _flags tshort))
                        (Sassign
                          (Efield
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar _generatedNode (tptr (Tstruct _GraphNodeGenerated noattr)))
                                  (Tstruct _GraphNodeGenerated noattr))
                                _fnNode (Tstruct _FnGraphNode noattr)) _node
                              (Tstruct _GraphNode noattr)) _flags tshort)
                          (Ebinop Oor
                            (Ebinop Oand (Etempvar _t'22 tshort)
                              (Econst_int (Int.repr 255) tint) tint)
                            (Econst_int (Int.repr 256) tint) tint)))
                      (Ssequence
                        (Ssequence
                          (Sset _n
                            (Ecast (Econst_int (Int.repr 0) tint) tshort))
                          (Sloop
                            (Ssequence
                              (Sifthenelse (Ebinop Ole (Etempvar _n tshort)
                                             (Econst_int (Int.repr 20) tint)
                                             tint)
                                Sskip
                                Sbreak)
                              (Ssequence
                                (Sset _row
                                  (Ecast
                                    (Ebinop Odiv (Etempvar _n tshort)
                                      (Econst_int (Int.repr 3) tint) tint)
                                    tshort))
                                (Ssequence
                                  (Sset _col
                                    (Ecast
                                      (Ebinop Omod (Etempvar _n tshort)
                                        (Econst_int (Int.repr 3) tint) tint)
                                      tshort))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'21
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _sp64 (tptr tshort))
                                            (Ebinop Oadd
                                              (Ebinop Omul
                                                (Etempvar _n tshort)
                                                (Econst_int (Int.repr 4) tint)
                                                tint)
                                              (Econst_int (Int.repr 0) tint)
                                              tint) (tptr tshort)) tshort))
                                      (Sset _x
                                        (Ecast (Etempvar _t'21 tshort)
                                          tshort)))
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'19
                                            (Evar _sFlyingCarpetRippleTimer tshort))
                                          (Ssequence
                                            (Sset _t'20
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _gSineTable (tarray tfloat 0))
                                                  (Ebinop Oshr
                                                    (Ecast
                                                      (Ebinop Oadd
                                                        (Ebinop Oadd
                                                          (Etempvar _t'19 tshort)
                                                          (Ebinop Oshl
                                                            (Etempvar _row tshort)
                                                            (Econst_int (Int.repr 12) tint)
                                                            tint) tint)
                                                        (Ebinop Oshl
                                                          (Etempvar _col tshort)
                                                          (Econst_int (Int.repr 14) tint)
                                                          tint) tint)
                                                      tushort)
                                                    (Econst_int (Int.repr 4) tint)
                                                    tint) (tptr tfloat))
                                                tfloat))
                                            (Scall (Some _t'5)
                                              (Evar _round_float (Tfunction
                                                                   (tfloat ::
                                                                    nil)
                                                                   tshort
                                                                   cc_default))
                                              ((Ebinop Omul
                                                 (Etempvar _t'20 tfloat)
                                                 (Econst_float (Float.of_bits (Int64.repr 4626322717216342016)) tdouble)
                                                 tdouble) :: nil))))
                                        (Sset _y
                                          (Ecast (Etempvar _t'5 tshort)
                                            tshort)))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'18
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _sp64 (tptr tshort))
                                                (Ebinop Oadd
                                                  (Ebinop Omul
                                                    (Etempvar _n tshort)
                                                    (Econst_int (Int.repr 4) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) (tptr tshort))
                                              tshort))
                                          (Sset _z
                                            (Ecast (Etempvar _t'18 tshort)
                                              tshort)))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'17
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _sp64 (tptr tshort))
                                                  (Ebinop Oadd
                                                    (Ebinop Omul
                                                      (Etempvar _n tshort)
                                                      (Econst_int (Int.repr 4) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 2) tint)
                                                    tint) (tptr tshort))
                                                tshort))
                                            (Sset _tx
                                              (Ecast (Etempvar _t'17 tshort)
                                                tshort)))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'16
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _sp64 (tptr tshort))
                                                    (Ebinop Oadd
                                                      (Ebinop Omul
                                                        (Etempvar _n tshort)
                                                        (Econst_int (Int.repr 4) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 3) tint)
                                                      tint) (tptr tshort))
                                                  tshort))
                                              (Sset _ty
                                                (Ecast
                                                  (Etempvar _t'16 tshort)
                                                  tshort)))
                                            (Scall None
                                              (Evar _make_vertex (Tfunction
                                                                   ((tptr (Tunion __463 noattr)) ::
                                                                    tint ::
                                                                    tshort ::
                                                                    tshort ::
                                                                    tshort ::
                                                                    tshort ::
                                                                    tshort ::
                                                                    tuchar ::
                                                                    tuchar ::
                                                                    tuchar ::
                                                                    tuchar ::
                                                                    nil)
                                                                   tvoid
                                                                   cc_default))
                                              ((Etempvar _verts (tptr (Tunion __463 noattr))) ::
                                               (Etempvar _n tshort) ::
                                               (Etempvar _x tshort) ::
                                               (Etempvar _y tshort) ::
                                               (Etempvar _z tshort) ::
                                               (Etempvar _tx tshort) ::
                                               (Etempvar _ty tshort) ::
                                               (Econst_int (Int.repr 0) tint) ::
                                               (Econst_int (Int.repr 127) tint) ::
                                               (Econst_int (Int.repr 0) tint) ::
                                               (Econst_int (Int.repr 255) tint) ::
                                               nil))))))))))
                            (Sset _n
                              (Ecast
                                (Ebinop Oadd (Etempvar _n tshort)
                                  (Econst_int (Int.repr 1) tint) tint)
                                tshort))))
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Sset _t'6
                                  (Etempvar _displayListHead (tptr (Tunion __549 noattr))))
                                (Sset _displayListHead
                                  (Ebinop Oadd
                                    (Etempvar _t'6 (tptr (Tunion __549 noattr)))
                                    (Econst_int (Int.repr 1) tint)
                                    (tptr (Tunion __549 noattr)))))
                              (Sset __g
                                (Ecast
                                  (Etempvar _t'6 (tptr (Tunion __549 noattr)))
                                  (tptr (Tunion __549 noattr)))))
                            (Ssequence
                              (Sassign
                                (Efield
                                  (Efield
                                    (Ederef
                                      (Etempvar __g (tptr (Tunion __549 noattr)))
                                      (Tunion __549 noattr)) _words
                                    (Tstruct __547 noattr)) _w0 tuint)
                                (Ebinop Oor
                                  (Ebinop Oor
                                    (Ecast
                                      (Ebinop Oshl
                                        (Ebinop Oand
                                          (Ecast
                                            (Econst_int (Int.repr 222) tint)
                                            tuint)
                                          (Ebinop Osub
                                            (Ebinop Oshl
                                              (Econst_int (Int.repr 1) tint)
                                              (Econst_int (Int.repr 8) tint)
                                              tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint) tuint)
                                        (Econst_int (Int.repr 24) tint)
                                        tuint) tuint)
                                    (Ecast
                                      (Ebinop Oshl
                                        (Ebinop Oand
                                          (Ecast
                                            (Econst_int (Int.repr 0) tint)
                                            tuint)
                                          (Ebinop Osub
                                            (Ebinop Oshl
                                              (Econst_int (Int.repr 1) tint)
                                              (Econst_int (Int.repr 8) tint)
                                              tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint) tuint)
                                        (Econst_int (Int.repr 16) tint)
                                        tuint) tuint) tuint)
                                  (Ecast
                                    (Ebinop Oshl
                                      (Ebinop Oand
                                        (Ecast (Econst_int (Int.repr 0) tint)
                                          tuint)
                                        (Ebinop Osub
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 1) tint)
                                            (Econst_int (Int.repr 16) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 0) tint) tuint)
                                    tuint) tuint))
                              (Sassign
                                (Efield
                                  (Efield
                                    (Ederef
                                      (Etempvar __g (tptr (Tunion __549 noattr)))
                                      (Tunion __549 noattr)) _words
                                    (Tstruct __547 noattr)) _w1 tuint)
                                (Ecast
                                  (Evar _dl_flying_carpet_begin (tarray (Tunion __549 noattr) 0))
                                  tuint))))
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'7
                                    (Etempvar _displayListHead (tptr (Tunion __549 noattr))))
                                  (Sset _displayListHead
                                    (Ebinop Oadd
                                      (Etempvar _t'7 (tptr (Tunion __549 noattr)))
                                      (Econst_int (Int.repr 1) tint)
                                      (tptr (Tunion __549 noattr)))))
                                (Sset __g__1
                                  (Ecast
                                    (Etempvar _t'7 (tptr (Tunion __549 noattr)))
                                    (tptr (Tunion __549 noattr)))))
                              (Ssequence
                                (Sassign
                                  (Efield
                                    (Efield
                                      (Ederef
                                        (Etempvar __g__1 (tptr (Tunion __549 noattr)))
                                        (Tunion __549 noattr)) _words
                                      (Tstruct __547 noattr)) _w0 tuint)
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Econst_int (Int.repr 1) tint)
                                              tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 8) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 24) tint)
                                          tuint) tuint)
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Econst_int (Int.repr 12) tint)
                                              tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 8) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 12) tint)
                                          tuint) tuint) tuint)
                                    (Ecast
                                      (Ebinop Oshl
                                        (Ebinop Oand
                                          (Ecast
                                            (Ebinop Oadd
                                              (Econst_int (Int.repr 0) tint)
                                              (Econst_int (Int.repr 12) tint)
                                              tint) tuint)
                                          (Ebinop Osub
                                            (Ebinop Oshl
                                              (Econst_int (Int.repr 1) tint)
                                              (Econst_int (Int.repr 7) tint)
                                              tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint) tuint)
                                        (Econst_int (Int.repr 1) tint) tuint)
                                      tuint) tuint))
                                (Sassign
                                  (Efield
                                    (Efield
                                      (Ederef
                                        (Etempvar __g__1 (tptr (Tunion __549 noattr)))
                                        (Tunion __549 noattr)) _words
                                      (Tstruct __547 noattr)) _w1 tuint)
                                  (Ecast
                                    (Etempvar _verts (tptr (Tunion __463 noattr)))
                                    tuint))))
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'8
                                      (Etempvar _displayListHead (tptr (Tunion __549 noattr))))
                                    (Sset _displayListHead
                                      (Ebinop Oadd
                                        (Etempvar _t'8 (tptr (Tunion __549 noattr)))
                                        (Econst_int (Int.repr 1) tint)
                                        (tptr (Tunion __549 noattr)))))
                                  (Sset __g__2
                                    (Ecast
                                      (Etempvar _t'8 (tptr (Tunion __549 noattr)))
                                      (tptr (Tunion __549 noattr)))))
                                (Ssequence
                                  (Sassign
                                    (Efield
                                      (Efield
                                        (Ederef
                                          (Etempvar __g__2 (tptr (Tunion __549 noattr)))
                                          (Tunion __549 noattr)) _words
                                        (Tstruct __547 noattr)) _w0 tuint)
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Ecast
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ecast
                                                (Econst_int (Int.repr 222) tint)
                                                tuint)
                                              (Ebinop Osub
                                                (Ebinop Oshl
                                                  (Econst_int (Int.repr 1) tint)
                                                  (Econst_int (Int.repr 8) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 24) tint)
                                            tuint) tuint)
                                        (Ecast
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ecast
                                                (Econst_int (Int.repr 0) tint)
                                                tuint)
                                              (Ebinop Osub
                                                (Ebinop Oshl
                                                  (Econst_int (Int.repr 1) tint)
                                                  (Econst_int (Int.repr 8) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 16) tint)
                                            tuint) tuint) tuint)
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Econst_int (Int.repr 0) tint)
                                              tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 16) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 0) tint)
                                          tuint) tuint) tuint))
                                  (Sassign
                                    (Efield
                                      (Efield
                                        (Ederef
                                          (Etempvar __g__2 (tptr (Tunion __549 noattr)))
                                          (Tunion __549 noattr)) _words
                                        (Tstruct __547 noattr)) _w1 tuint)
                                    (Ecast
                                      (Evar _dl_flying_carpet_model_half (tarray (Tunion __549 noattr) 0))
                                      tuint))))
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'9
                                        (Etempvar _displayListHead (tptr (Tunion __549 noattr))))
                                      (Sset _displayListHead
                                        (Ebinop Oadd
                                          (Etempvar _t'9 (tptr (Tunion __549 noattr)))
                                          (Econst_int (Int.repr 1) tint)
                                          (tptr (Tunion __549 noattr)))))
                                    (Sset __g__3
                                      (Ecast
                                        (Etempvar _t'9 (tptr (Tunion __549 noattr)))
                                        (tptr (Tunion __549 noattr)))))
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Efield
                                          (Ederef
                                            (Etempvar __g__3 (tptr (Tunion __549 noattr)))
                                            (Tunion __549 noattr)) _words
                                          (Tstruct __547 noattr)) _w0 tuint)
                                      (Ebinop Oor
                                        (Ebinop Oor
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Econst_int (Int.repr 1) tint)
                                                  tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 8) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 24) tint)
                                              tuint) tuint)
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Econst_int (Int.repr 12) tint)
                                                  tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 8) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 12) tint)
                                              tuint) tuint) tuint)
                                        (Ecast
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ecast
                                                (Ebinop Oadd
                                                  (Econst_int (Int.repr 0) tint)
                                                  (Econst_int (Int.repr 12) tint)
                                                  tint) tuint)
                                              (Ebinop Osub
                                                (Ebinop Oshl
                                                  (Econst_int (Int.repr 1) tint)
                                                  (Econst_int (Int.repr 7) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 1) tint)
                                            tuint) tuint) tuint))
                                    (Sassign
                                      (Efield
                                        (Efield
                                          (Ederef
                                            (Etempvar __g__3 (tptr (Tunion __549 noattr)))
                                            (Tunion __549 noattr)) _words
                                          (Tstruct __547 noattr)) _w1 tuint)
                                      (Ecast
                                        (Ebinop Oadd
                                          (Etempvar _verts (tptr (Tunion __463 noattr)))
                                          (Econst_int (Int.repr 9) tint)
                                          (tptr (Tunion __463 noattr)))
                                        tuint))))
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'10
                                          (Etempvar _displayListHead (tptr (Tunion __549 noattr))))
                                        (Sset _displayListHead
                                          (Ebinop Oadd
                                            (Etempvar _t'10 (tptr (Tunion __549 noattr)))
                                            (Econst_int (Int.repr 1) tint)
                                            (tptr (Tunion __549 noattr)))))
                                      (Sset __g__4
                                        (Ecast
                                          (Etempvar _t'10 (tptr (Tunion __549 noattr)))
                                          (tptr (Tunion __549 noattr)))))
                                    (Ssequence
                                      (Sassign
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar __g__4 (tptr (Tunion __549 noattr)))
                                              (Tunion __549 noattr)) _words
                                            (Tstruct __547 noattr)) _w0
                                          tuint)
                                        (Ebinop Oor
                                          (Ebinop Oor
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 222) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 8) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 24) tint)
                                                tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 0) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 8) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 16) tint)
                                                tuint) tuint) tuint)
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Econst_int (Int.repr 0) tint)
                                                  tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 16) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 0) tint)
                                              tuint) tuint) tuint))
                                      (Sassign
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar __g__4 (tptr (Tunion __549 noattr)))
                                              (Tunion __549 noattr)) _words
                                            (Tstruct __547 noattr)) _w1
                                          tuint)
                                        (Ecast
                                          (Evar _dl_flying_carpet_model_half (tarray (Tunion __549 noattr) 0))
                                          tuint))))
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'11
                                            (Etempvar _displayListHead (tptr (Tunion __549 noattr))))
                                          (Sset _displayListHead
                                            (Ebinop Oadd
                                              (Etempvar _t'11 (tptr (Tunion __549 noattr)))
                                              (Econst_int (Int.repr 1) tint)
                                              (tptr (Tunion __549 noattr)))))
                                        (Sset __g__5
                                          (Ecast
                                            (Etempvar _t'11 (tptr (Tunion __549 noattr)))
                                            (tptr (Tunion __549 noattr)))))
                                      (Ssequence
                                        (Sassign
                                          (Efield
                                            (Efield
                                              (Ederef
                                                (Etempvar __g__5 (tptr (Tunion __549 noattr)))
                                                (Tunion __549 noattr)) _words
                                              (Tstruct __547 noattr)) _w0
                                            tuint)
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ecast
                                                (Ebinop Oshl
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Econst_int (Int.repr 222) tint)
                                                      tuint)
                                                    (Ebinop Osub
                                                      (Ebinop Oshl
                                                        (Econst_int (Int.repr 1) tint)
                                                        (Econst_int (Int.repr 8) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 24) tint)
                                                  tuint) tuint)
                                              (Ecast
                                                (Ebinop Oshl
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Econst_int (Int.repr 0) tint)
                                                      tuint)
                                                    (Ebinop Osub
                                                      (Ebinop Oshl
                                                        (Econst_int (Int.repr 1) tint)
                                                        (Econst_int (Int.repr 8) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 16) tint)
                                                  tuint) tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 0) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 16) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 0) tint)
                                                tuint) tuint) tuint))
                                        (Sassign
                                          (Efield
                                            (Efield
                                              (Ederef
                                                (Etempvar __g__5 (tptr (Tunion __549 noattr)))
                                                (Tunion __549 noattr)) _words
                                              (Tstruct __547 noattr)) _w1
                                            tuint)
                                          (Ecast
                                            (Evar _dl_flying_carpet_end (tarray (Tunion __549 noattr) 0))
                                            tuint))))
                                    (Ssequence
                                      (Ssequence
                                        (Sset __g__6
                                          (Ecast
                                            (Etempvar _displayListHead (tptr (Tunion __549 noattr)))
                                            (tptr (Tunion __549 noattr))))
                                        (Ssequence
                                          (Sassign
                                            (Efield
                                              (Efield
                                                (Ederef
                                                  (Etempvar __g__6 (tptr (Tunion __549 noattr)))
                                                  (Tunion __549 noattr))
                                                _words
                                                (Tstruct __547 noattr)) _w0
                                              tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 223) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 8) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 24) tint)
                                                tuint) tuint))
                                          (Sassign
                                            (Efield
                                              (Efield
                                                (Ederef
                                                  (Etempvar __g__6 (tptr (Tunion __549 noattr)))
                                                  (Tunion __549 noattr))
                                                _words
                                                (Tstruct __547 noattr)) _w1
                                              tuint)
                                            (Econst_int (Int.repr 0) tint))))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'15
                                            (Evar _gCurGraphNodeObject (tptr (Tstruct _GraphNodeObject noattr))))
                                          (Sset _curGraphNodeObject
                                            (Ecast
                                              (Etempvar _t'15 (tptr (Tstruct _GraphNodeObject noattr)))
                                              (tptr (Tstruct _Object noattr)))))
                                        (Ssequence
                                          (Sset _t'12
                                            (Evar _gMarioObject (tptr (Tstruct _Object noattr))))
                                          (Ssequence
                                            (Sset _t'13
                                              (Efield
                                                (Ederef
                                                  (Etempvar _t'12 (tptr (Tstruct _Object noattr)))
                                                  (Tstruct _Object noattr))
                                                _platform
                                                (tptr (Tstruct _Object noattr))))
                                            (Sifthenelse (Ebinop Oeq
                                                           (Etempvar _t'13 (tptr (Tstruct _Object noattr)))
                                                           (Etempvar _curGraphNodeObject (tptr (Tstruct _Object noattr)))
                                                           tint)
                                              (Sassign
                                                (Evar _gFlyingCarpetState tschar)
                                                (Econst_int (Int.repr 2) tint))
                                              (Ssequence
                                                (Sset _t'14
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Efield
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _curGraphNodeObject (tptr (Tstruct _Object noattr)))
                                                            (Tstruct _Object noattr))
                                                          _rawData
                                                          (Tunion __764 noattr))
                                                        _asF32
                                                        (tarray tfloat 80))
                                                      (Econst_int (Int.repr 12) tint)
                                                      (tptr tfloat)) tfloat))
                                                (Sifthenelse (Ebinop One
                                                               (Etempvar _t'14 tfloat)
                                                               (Econst_float (Float.of_bits (Int64.repr 0)) tdouble)
                                                               tint)
                                                  (Sassign
                                                    (Evar _gFlyingCarpetState tschar)
                                                    (Econst_int (Int.repr 1) tint))
                                                  (Sassign
                                                    (Evar _gFlyingCarpetState tschar)
                                                    (Econst_int (Int.repr 0) tint)))))))))))))))))))))
            Sskip)
          (Sreturn (Some (Etempvar _displayList (tptr (Tunion __549 noattr))))))))))
|}.

Definition f_geo_exec_cake_end_screen := {|
  fn_return := (tptr (Tunion __549 noattr));
  fn_callconv := cc_default;
  fn_params := ((_callContext, tint) ::
                (_node, (tptr (Tstruct _GraphNode noattr))) ::
                (_mtx, (tptr tvoid)) :: nil);
  fn_vars := nil;
  fn_temps := ((_generatedNode, (tptr (Tstruct _GraphNodeGenerated noattr))) ::
               (_displayList, (tptr (Tunion __549 noattr))) ::
               (_displayListHead, (tptr (Tunion __549 noattr))) ::
               (__g, (tptr (Tunion __549 noattr))) ::
               (__g__1, (tptr (Tunion __549 noattr))) ::
               (__g__2, (tptr (Tunion __549 noattr))) ::
               (_t'3, (tptr (Tunion __549 noattr))) ::
               (_t'2, (tptr (Tunion __549 noattr))) ::
               (_t'1, (tptr tvoid)) :: (_t'4, tshort) :: nil);
  fn_body :=
(Ssequence
  (Sset _generatedNode
    (Ecast (Etempvar _node (tptr (Tstruct _GraphNode noattr)))
      (tptr (Tstruct _GraphNodeGenerated noattr))))
  (Ssequence
    (Sset _displayList (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
    (Ssequence
      (Sset _displayListHead
        (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
      (Ssequence
        (Sifthenelse (Ebinop Oeq (Etempvar _callContext tint)
                       (Econst_int (Int.repr 1) tint) tint)
          (Ssequence
            (Ssequence
              (Scall (Some _t'1)
                (Evar _alloc_display_list (Tfunction (tuint :: nil)
                                            (tptr tvoid) cc_default))
                ((Ebinop Omul (Econst_int (Int.repr 3) tint)
                   (Esizeof (Tunion __549 noattr) tuint) tuint) :: nil))
              (Sset _displayList (Etempvar _t'1 (tptr tvoid))))
            (Ssequence
              (Sset _displayListHead
                (Etempvar _displayList (tptr (Tunion __549 noattr))))
              (Ssequence
                (Ssequence
                  (Sset _t'4
                    (Efield
                      (Efield
                        (Efield
                          (Ederef
                            (Etempvar _generatedNode (tptr (Tstruct _GraphNodeGenerated noattr)))
                            (Tstruct _GraphNodeGenerated noattr)) _fnNode
                          (Tstruct _FnGraphNode noattr)) _node
                        (Tstruct _GraphNode noattr)) _flags tshort))
                  (Sassign
                    (Efield
                      (Efield
                        (Efield
                          (Ederef
                            (Etempvar _generatedNode (tptr (Tstruct _GraphNodeGenerated noattr)))
                            (Tstruct _GraphNodeGenerated noattr)) _fnNode
                          (Tstruct _FnGraphNode noattr)) _node
                        (Tstruct _GraphNode noattr)) _flags tshort)
                    (Ebinop Oor
                      (Ebinop Oand (Etempvar _t'4 tshort)
                        (Econst_int (Int.repr 255) tint) tint)
                      (Econst_int (Int.repr 256) tint) tint)))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Sset _t'2
                          (Etempvar _displayListHead (tptr (Tunion __549 noattr))))
                        (Sset _displayListHead
                          (Ebinop Oadd
                            (Etempvar _t'2 (tptr (Tunion __549 noattr)))
                            (Econst_int (Int.repr 1) tint)
                            (tptr (Tunion __549 noattr)))))
                      (Sset __g
                        (Ecast (Etempvar _t'2 (tptr (Tunion __549 noattr)))
                          (tptr (Tunion __549 noattr)))))
                    (Ssequence
                      (Sassign
                        (Efield
                          (Efield
                            (Ederef
                              (Etempvar __g (tptr (Tunion __549 noattr)))
                              (Tunion __549 noattr)) _words
                            (Tstruct __547 noattr)) _w0 tuint)
                        (Ebinop Oor
                          (Ebinop Oor
                            (Ecast
                              (Ebinop Oshl
                                (Ebinop Oand
                                  (Ecast (Econst_int (Int.repr 222) tint)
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
                                  (Ecast (Econst_int (Int.repr 0) tint)
                                    tuint)
                                  (Ebinop Osub
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 8) tint) tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  tuint) (Econst_int (Int.repr 16) tint)
                                tuint) tuint) tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 0) tint) tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 16) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 0) tint) tuint) tuint)
                          tuint))
                      (Sassign
                        (Efield
                          (Efield
                            (Ederef
                              (Etempvar __g (tptr (Tunion __549 noattr)))
                              (Tunion __549 noattr)) _words
                            (Tstruct __547 noattr)) _w1 tuint)
                        (Ecast
                          (Evar _dl_proj_mtx_fullscreen (tarray (Tunion __549 noattr) 0))
                          tuint))))
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Sset _t'3
                            (Etempvar _displayListHead (tptr (Tunion __549 noattr))))
                          (Sset _displayListHead
                            (Ebinop Oadd
                              (Etempvar _t'3 (tptr (Tunion __549 noattr)))
                              (Econst_int (Int.repr 1) tint)
                              (tptr (Tunion __549 noattr)))))
                        (Sset __g__1
                          (Ecast (Etempvar _t'3 (tptr (Tunion __549 noattr)))
                            (tptr (Tunion __549 noattr)))))
                      (Ssequence
                        (Sassign
                          (Efield
                            (Efield
                              (Ederef
                                (Etempvar __g__1 (tptr (Tunion __549 noattr)))
                                (Tunion __549 noattr)) _words
                              (Tstruct __547 noattr)) _w0 tuint)
                          (Ebinop Oor
                            (Ebinop Oor
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast (Econst_int (Int.repr 222) tint)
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
                                    (Ecast (Econst_int (Int.repr 0) tint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 8) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tuint) (Econst_int (Int.repr 16) tint)
                                  tuint) tuint) tuint)
                            (Ecast
                              (Ebinop Oshl
                                (Ebinop Oand
                                  (Ecast (Econst_int (Int.repr 0) tint)
                                    tuint)
                                  (Ebinop Osub
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 16) tint) tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  tuint) (Econst_int (Int.repr 0) tint)
                                tuint) tuint) tuint))
                        (Sassign
                          (Efield
                            (Efield
                              (Ederef
                                (Etempvar __g__1 (tptr (Tunion __549 noattr)))
                                (Tunion __549 noattr)) _words
                              (Tstruct __547 noattr)) _w1 tuint)
                          (Ecast
                            (Evar _dl_cake_end_screen (tarray (Tunion __549 noattr) 0))
                            tuint))))
                    (Ssequence
                      (Sset __g__2
                        (Ecast
                          (Etempvar _displayListHead (tptr (Tunion __549 noattr)))
                          (tptr (Tunion __549 noattr))))
                      (Ssequence
                        (Sassign
                          (Efield
                            (Efield
                              (Ederef
                                (Etempvar __g__2 (tptr (Tunion __549 noattr)))
                                (Tunion __549 noattr)) _words
                              (Tstruct __547 noattr)) _w0 tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 223) tint)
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
                                (Etempvar __g__2 (tptr (Tunion __549 noattr)))
                                (Tunion __549 noattr)) _words
                              (Tstruct __547 noattr)) _w1 tuint)
                          (Econst_int (Int.repr 0) tint)))))))))
          Sskip)
        (Sreturn (Some (Etempvar _displayList (tptr (Tunion __549 noattr)))))))))
|}.

Definition composites : list composite_definition :=
(Composite __459 Struct
   (Member_plain _ob (tarray tshort 3) :: Member_plain _flag tushort ::
    Member_plain _tc (tarray tshort 2) ::
    Member_plain _cn (tarray tuchar 4) :: nil)
   noattr ::
 Composite __461 Struct
   (Member_plain _ob (tarray tshort 3) :: Member_plain _flag tushort ::
    Member_plain _tc (tarray tshort 2) ::
    Member_plain _n (tarray tschar 3) :: Member_plain _a tuchar :: nil)
   noattr ::
 Composite __463 Union
   (Member_plain _v (Tstruct __459 noattr) ::
    Member_plain _n (Tstruct __461 noattr) ::
    Member_plain _force_structure_alignment tlong :: nil)
   noattr ::
 Composite __469 Struct
   (Member_plain _flag tuchar :: Member_plain _v (tarray tuchar 3) :: nil)
   noattr ::
 Composite __510 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _par I32 Unsigned noattr 8 false ::
    Member_bitfield _len I32 Unsigned noattr 16 false ::
    Member_plain _addr tuint :: nil)
   noattr ::
 Composite __512 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad I32 Signed noattr 24 false ::
    Member_plain _tri (Tstruct __469 noattr) :: nil)
   noattr ::
 Composite __514 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad1 I32 Signed noattr 24 false ::
    Member_bitfield _pad2 I32 Signed noattr 24 false ::
    Member_bitfield _param I8 Unsigned noattr 8 false :: nil)
   noattr ::
 Composite __516 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad0 I32 Signed noattr 8 false ::
    Member_bitfield _mw_index I32 Signed noattr 8 false ::
    Member_bitfield _number I32 Signed noattr 8 false ::
    Member_bitfield _pad1 I32 Signed noattr 8 false ::
    Member_bitfield _base I32 Signed noattr 24 false :: nil)
   noattr ::
 Composite __518 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad0 I32 Signed noattr 8 false ::
    Member_bitfield _sft I32 Signed noattr 8 false ::
    Member_bitfield _len I32 Signed noattr 8 false ::
    Member_bitfield _data I32 Unsigned noattr 32 false :: nil)
   noattr ::
 Composite __520 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad0 I32 Signed noattr 8 false ::
    Member_bitfield _sft I32 Signed noattr 8 false ::
    Member_bitfield _len I32 Signed noattr 8 false ::
    Member_bitfield _data I32 Unsigned noattr 32 false :: nil)
   noattr ::
 Composite __522 Struct
   (Member_plain _cmd tuchar :: Member_plain _lodscale tuchar ::
    Member_plain _tile tuchar :: Member_plain _on tuchar ::
    Member_plain _s tushort :: Member_plain _t tushort :: nil)
   noattr ::
 Composite __524 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad I32 Signed noattr 24 false ::
    Member_plain _line (Tstruct __469 noattr) :: nil)
   noattr ::
 Composite __526 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad1 I32 Signed noattr 24 false ::
    Member_plain _pad2 tshort :: Member_plain _scale tshort :: nil)
   noattr ::
 Composite __528 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _fmt I32 Unsigned noattr 3 false ::
    Member_bitfield _siz I32 Unsigned noattr 2 false ::
    Member_bitfield _pad I32 Unsigned noattr 7 false ::
    Member_bitfield _wd I32 Unsigned noattr 12 false ::
    Member_plain _dram tuint :: nil)
   noattr ::
 Composite __530 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _muxs0 I32 Unsigned noattr 24 false ::
    Member_bitfield _muxs1 I32 Unsigned noattr 32 false :: nil)
   noattr ::
 Composite __532 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_plain _pad tuchar :: Member_plain _prim_min_level tuchar ::
    Member_plain _prim_level tuchar :: Member_plain _color tuint :: nil)
   noattr ::
 Composite __534 Struct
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
 Composite __536 Struct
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
 Composite __538 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _sl I32 Unsigned noattr 12 false ::
    Member_bitfield _tl I32 Unsigned noattr 12 false ::
    Member_bitfield _pad I32 Signed noattr 5 false ::
    Member_bitfield _tile I32 Unsigned noattr 3 false ::
    Member_bitfield _sh I32 Unsigned noattr 12 false ::
    Member_bitfield _th I32 Unsigned noattr 12 false :: nil)
   noattr ::
 Composite __547 Struct
   (Member_plain _w0 tuint :: Member_plain _w1 tuint :: nil)
   noattr ::
 Composite __549 Union
   (Member_plain _words (Tstruct __547 noattr) ::
    Member_plain _dma (Tstruct __510 noattr) ::
    Member_plain _tri (Tstruct __512 noattr) ::
    Member_plain _line (Tstruct __524 noattr) ::
    Member_plain _popmtx (Tstruct __514 noattr) ::
    Member_plain _segment (Tstruct __516 noattr) ::
    Member_plain _setothermodeH (Tstruct __520 noattr) ::
    Member_plain _setothermodeL (Tstruct __518 noattr) ::
    Member_plain _texture (Tstruct __522 noattr) ::
    Member_plain _perspnorm (Tstruct __526 noattr) ::
    Member_plain _setimg (Tstruct __528 noattr) ::
    Member_plain _setcombine (Tstruct __530 noattr) ::
    Member_plain _setcolor (Tstruct __532 noattr) ::
    Member_plain _fillrect (Tstruct __534 noattr) ::
    Member_plain _settile (Tstruct __536 noattr) ::
    Member_plain _loadtile (Tstruct __538 noattr) ::
    Member_plain _settilesize (Tstruct __538 noattr) ::
    Member_plain _loadtlut (Tstruct __538 noattr) ::
    Member_plain _force_structure_alignment tlong :: nil)
   noattr ::
 Composite _Animation Struct
   (Member_plain _flags tshort :: Member_plain _animYTransDivisor tshort ::
    Member_plain _startFrame tshort :: Member_plain _loopStart tshort ::
    Member_plain _loopEnd tshort :: Member_plain _unusedBoneCount tshort ::
    Member_plain _values (tptr tshort) ::
    Member_plain _index (tptr tushort) :: Member_plain _length tuint :: nil)
   noattr ::
 Composite _GraphNode Struct
   (Member_plain _type tshort :: Member_plain _flags tshort ::
    Member_plain _prev (tptr (Tstruct _GraphNode noattr)) ::
    Member_plain _next (tptr (Tstruct _GraphNode noattr)) ::
    Member_plain _parent (tptr (Tstruct _GraphNode noattr)) ::
    Member_plain _children (tptr (Tstruct _GraphNode noattr)) :: nil)
   noattr ::
 Composite _AnimInfo Struct
   (Member_plain _animID tshort :: Member_plain _animYTrans tshort ::
    Member_plain _curAnim (tptr (Tstruct _Animation noattr)) ::
    Member_plain _animFrame tshort :: Member_plain _animTimer tushort ::
    Member_plain _animFrameAccelAssist tint ::
    Member_plain _animAccel tint :: nil)
   noattr ::
 Composite _GraphNodeObject Struct
   (Member_plain _node (Tstruct _GraphNode noattr) ::
    Member_plain _sharedChild (tptr (Tstruct _GraphNode noattr)) ::
    Member_plain _areaIndex tschar :: Member_plain _activeAreaIndex tschar ::
    Member_plain _angle (tarray tshort 3) ::
    Member_plain _pos (tarray tfloat 3) ::
    Member_plain _scale (tarray tfloat 3) ::
    Member_plain _animInfo (Tstruct _AnimInfo noattr) ::
    Member_plain _unk4C (tptr (Tstruct _SpawnInfo noattr)) ::
    Member_plain _throwMatrix (tptr (tarray (tarray tfloat 4) 4)) ::
    Member_plain _cameraToObject (tarray tfloat 3) :: nil)
   noattr ::
 Composite _ObjectNode Struct
   (Member_plain _gfx (Tstruct _GraphNodeObject noattr) ::
    Member_plain _next (tptr (Tstruct _ObjectNode noattr)) ::
    Member_plain _prev (tptr (Tstruct _ObjectNode noattr)) :: nil)
   noattr ::
 Composite __764 Union
   (Member_plain _asU32 (tarray tuint 80) ::
    Member_plain _asS32 (tarray tint 80) ::
    Member_plain _asS16 (tarray (tarray tshort 2) 80) ::
    Member_plain _asF32 (tarray tfloat 80) ::
    Member_plain _asS16P (tarray (tptr tshort) 80) ::
    Member_plain _asS32P (tarray (tptr tint) 80) ::
    Member_plain _asAnims
      (tarray (tptr (tptr (Tstruct _Animation noattr))) 80) ::
    Member_plain _asWaypoint (tarray (tptr (Tstruct _Waypoint noattr)) 80) ::
    Member_plain _asChainSegment
      (tarray (tptr (Tstruct _ChainSegment noattr)) 80) ::
    Member_plain _asObject (tarray (tptr (Tstruct _Object noattr)) 80) ::
    Member_plain _asSurface (tarray (tptr (Tstruct _Surface noattr)) 80) ::
    Member_plain _asVoidPtr (tarray (tptr tvoid) 80) ::
    Member_plain _asConstVoidPtr (tarray (tptr tvoid) 80) :: nil)
   noattr ::
 Composite _Object Struct
   (Member_plain _header (Tstruct _ObjectNode noattr) ::
    Member_plain _parentObj (tptr (Tstruct _Object noattr)) ::
    Member_plain _prevObj (tptr (Tstruct _Object noattr)) ::
    Member_plain _collidedObjInteractTypes tuint ::
    Member_plain _activeFlags tshort ::
    Member_plain _numCollidedObjs tshort ::
    Member_plain _collidedObjs (tarray (tptr (Tstruct _Object noattr)) 4) ::
    Member_plain _rawData (Tunion __764 noattr) ::
    Member_plain _unused1 tuint ::
    Member_plain _curBhvCommand (tptr tuint) ::
    Member_plain _bhvStackIndex tuint ::
    Member_plain _bhvStack (tarray tuint 8) ::
    Member_plain _bhvDelayTimer tshort ::
    Member_plain _respawnInfoType tshort ::
    Member_plain _hitboxRadius tfloat :: Member_plain _hitboxHeight tfloat ::
    Member_plain _hurtboxRadius tfloat ::
    Member_plain _hurtboxHeight tfloat ::
    Member_plain _hitboxDownOffset tfloat ::
    Member_plain _behavior (tptr tuint) :: Member_plain _unused2 tuint ::
    Member_plain _platform (tptr (Tstruct _Object noattr)) ::
    Member_plain _collisionData (tptr tvoid) ::
    Member_plain _transform (tarray (tarray tfloat 4) 4) ::
    Member_plain _respawnInfo (tptr tvoid) :: nil)
   noattr ::
 Composite _Waypoint Struct
   (Member_plain _flags tshort :: Member_plain _pos (tarray tshort 3) :: nil)
   noattr ::
 Composite __769 Struct
   (Member_plain _x tfloat :: Member_plain _y tfloat ::
    Member_plain _z tfloat :: nil)
   noattr ::
 Composite _Surface Struct
   (Member_plain _type tshort :: Member_plain _force tshort ::
    Member_plain _flags tschar :: Member_plain _room tschar ::
    Member_plain _lowerY tshort :: Member_plain _upperY tshort ::
    Member_plain _vertex1 (tarray tshort 3) ::
    Member_plain _vertex2 (tarray tshort 3) ::
    Member_plain _vertex3 (tarray tshort 3) ::
    Member_plain _normal (Tstruct __769 noattr) ::
    Member_plain _originOffset tfloat ::
    Member_plain _object (tptr (Tstruct _Object noattr)) :: nil)
   noattr ::
 Composite _FnGraphNode Struct
   (Member_plain _node (Tstruct _GraphNode noattr) ::
    Member_plain _func
      (tptr (Tfunction
              (tint :: (tptr (Tstruct _GraphNode noattr)) :: (tptr tvoid) ::
               nil) (tptr (Tunion __549 noattr)) cc_default)) :: nil)
   noattr ::
 Composite _GraphNodeGenerated Struct
   (Member_plain _fnNode (Tstruct _FnGraphNode noattr) ::
    Member_plain _parameter tuint :: nil)
   noattr ::
 Composite _SpawnInfo Struct
   (Member_plain _startPos (tarray tshort 3) ::
    Member_plain _startAngle (tarray tshort 3) ::
    Member_plain _areaIndex tschar :: Member_plain _activeAreaIndex tschar ::
    Member_plain _behaviorArg tuint ::
    Member_plain _behaviorScript (tptr tvoid) ::
    Member_plain _model (tptr (Tstruct _GraphNode noattr)) ::
    Member_plain _next (tptr (Tstruct _SpawnInfo noattr)) :: nil)
   noattr ::
 Composite _HudDisplay Struct
   (Member_plain _lives tshort :: Member_plain _coins tshort ::
    Member_plain _stars tshort :: Member_plain _wedges tshort ::
    Member_plain _keys tshort :: Member_plain _flags tshort ::
    Member_plain _timer tushort :: nil)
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
 (_segmented_to_virtual,
   Gfun(External (EF_external "segmented_to_virtual"
                   (mksignature (AST.Xptr :: nil) AST.Xptr cc_default))
     ((tptr tvoid) :: nil) (tptr tvoid) cc_default)) ::
 (_alloc_display_list,
   Gfun(External (EF_external "alloc_display_list"
                   (mksignature (AST.Xint :: nil) AST.Xptr cc_default))
     (tuint :: nil) (tptr tvoid) cc_default)) ::
 (_gSineTable, Gvar v_gSineTable) :: (_gHudDisplay, Gvar v_gHudDisplay) ::
 (_dl_castle_lobby_wing_cap_light, Gvar v_dl_castle_lobby_wing_cap_light) ::
 (_dl_cake_end_screen, Gvar v_dl_cake_end_screen) ::
 (_dl_flying_carpet_begin, Gvar v_dl_flying_carpet_begin) ::
 (_dl_flying_carpet_model_half, Gvar v_dl_flying_carpet_model_half) ::
 (_dl_flying_carpet_end, Gvar v_dl_flying_carpet_end) ::
 (_gMarioObject, Gvar v_gMarioObject) ::
 (_gCurGraphNodeObject, Gvar v_gCurGraphNodeObject) ::
 (_gAreaUpdateCounter, Gvar v_gAreaUpdateCounter) ::
 (_save_file_get_flags,
   Gfun(External (EF_external "save_file_get_flags"
                   (mksignature nil AST.Xint cc_default)) nil tuint
     cc_default)) ::
 (_dl_proj_mtx_fullscreen, Gvar v_dl_proj_mtx_fullscreen) ::
 (_flying_carpet_static_vertex_data, Gvar v_flying_carpet_static_vertex_data) ::
 (_sCurAreaTimer, Gvar v_sCurAreaTimer) ::
 (_sPrevAreaTimer, Gvar v_sPrevAreaTimer) ::
 (_sFlyingCarpetRippleTimer, Gvar v_sFlyingCarpetRippleTimer) ::
 (_gFlyingCarpetState, Gvar v_gFlyingCarpetState) ::
 (_make_vertex, Gfun(Internal f_make_vertex)) ::
 (_round_float, Gfun(Internal f_round_float)) ::
 (_geo_exec_inside_castle_light, Gfun(Internal f_geo_exec_inside_castle_light)) ::
 (_geo_exec_flying_carpet_timer_update, Gfun(Internal f_geo_exec_flying_carpet_timer_update)) ::
 (_geo_exec_flying_carpet_create, Gfun(Internal f_geo_exec_flying_carpet_create)) ::
 (_geo_exec_cake_end_screen, Gfun(Internal f_geo_exec_cake_end_screen)) ::
 nil).

Definition public_idents : list ident :=
(_geo_exec_cake_end_screen :: _geo_exec_flying_carpet_create ::
 _geo_exec_flying_carpet_timer_update :: _geo_exec_inside_castle_light ::
 _round_float :: _make_vertex :: _gFlyingCarpetState ::
 _flying_carpet_static_vertex_data :: _dl_proj_mtx_fullscreen ::
 _save_file_get_flags :: _gAreaUpdateCounter :: _gCurGraphNodeObject ::
 _gMarioObject :: _dl_flying_carpet_end :: _dl_flying_carpet_model_half ::
 _dl_flying_carpet_begin :: _dl_cake_end_screen ::
 _dl_castle_lobby_wing_cap_light :: _gHudDisplay :: _gSineTable ::
 _alloc_display_list :: _segmented_to_virtual :: ___builtin_debug ::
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


