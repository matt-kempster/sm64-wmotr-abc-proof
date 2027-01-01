(* ======================================================================
   GENERATED FILE -- DO NOT EDIT.
   Produced by: pipeline/clightgen.sh
   From source: vendor/sm64/src/game/screen_transition.c
   clightgen:   The CompCert CompCert AST generator, version 3.15
   Flags:       -normalize -nostdinc -fstruct-passing -Ivendor/sm64/include -Ivendor/sm64/build/us -Ivendor/sm64/build/us/include -Ivendor/sm64/src -Ivendor/sm64 -Ivendor/sm64/include/libc -DVERSION_US=1 -DF3DEX_GBI_2=1 -DF3DEX_GBI_SHARED=1 -D_FINALROM=1 -DTARGET_N64=1 -DNON_MATCHING=1 -DAVOID_UB=1 -D_LANGUAGE_C=1 -include pipeline/proof_n64.h (+ __stringlit_ -> __stringlit_screen_transition_)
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
  Definition source_file := "vendor/sm64/src/game/screen_transition.c".
  Definition normalized := true.
End Info.

Definition _AnimInfo : ident := $"AnimInfo".
Definition _Animation : ident := $"Animation".
Definition _Area : ident := $"Area".
Definition _Camera : ident := $"Camera".
Definition _ChainSegment : ident := $"ChainSegment".
Definition _FnGraphNode : ident := $"FnGraphNode".
Definition _GraphNode : ident := $"GraphNode".
Definition _GraphNodeGenerated : ident := $"GraphNodeGenerated".
Definition _GraphNodeObject : ident := $"GraphNodeObject".
Definition _GraphNodeRoot : ident := $"GraphNodeRoot".
Definition _InstantWarp : ident := $"InstantWarp".
Definition _Object : ident := $"Object".
Definition _ObjectNode : ident := $"ObjectNode".
Definition _ObjectWarpNode : ident := $"ObjectWarpNode".
Definition _SpawnInfo : ident := $"SpawnInfo".
Definition _Surface : ident := $"Surface".
Definition _UnusedArea28 : ident := $"UnusedArea28".
Definition _WarpNode : ident := $"WarpNode".
Definition _WarpTransitionData : ident := $"WarpTransitionData".
Definition _Waypoint : ident := $"Waypoint".
Definition _Whirlpool : ident := $"Whirlpool".
Definition __215 : ident := $"_anon_c9b4bb0e4774".
Definition __217 : ident := $"_anon_e8b0a4cbb468".
Definition __219 : ident := $"_anon_3c05f577debd".
Definition __225 : ident := $"_anon_492449ad5917".
Definition __266 : ident := $"_anon_b68c7cd607b8".
Definition __268 : ident := $"_anon_cc23475d879a".
Definition __270 : ident := $"_anon_582ea1ea7a16".
Definition __272 : ident := $"_anon_1f056269c846".
Definition __274 : ident := $"_anon_e728cafb3139_0".
Definition __276 : ident := $"_anon_e728cafb3139_1".
Definition __278 : ident := $"_anon_082533b0d3da".
Definition __280 : ident := $"_anon_326d1d817e71".
Definition __282 : ident := $"_anon_93f6c6d42751".
Definition __284 : ident := $"_anon_7fe8a69a4b23".
Definition __286 : ident := $"_anon_4f0efebcc12b".
Definition __288 : ident := $"_anon_aa3f148f9bf1".
Definition __290 : ident := $"_anon_336f2d3e0b53".
Definition __292 : ident := $"_anon_5b5ce0cbc558".
Definition __294 : ident := $"_anon_f17a035c1639".
Definition __303 : ident := $"_anon_50f496f0a47e".
Definition __305 : ident := $"_anon_56e646c222b2".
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
Definition __g__10 : ident := $"_g__10".
Definition __g__11 : ident := $"_g__11".
Definition __g__12 : ident := $"_g__12".
Definition __g__13 : ident := $"_g__13".
Definition __g__14 : ident := $"_g__14".
Definition __g__15 : ident := $"_g__15".
Definition __g__16 : ident := $"_g__16".
Definition __g__17 : ident := $"_g__17".
Definition __g__18 : ident := $"_g__18".
Definition __g__19 : ident := $"_g__19".
Definition __g__2 : ident := $"_g__2".
Definition __g__20 : ident := $"_g__20".
Definition __g__21 : ident := $"_g__21".
Definition __g__22 : ident := $"_g__22".
Definition __g__23 : ident := $"_g__23".
Definition __g__24 : ident := $"_g__24".
Definition __g__25 : ident := $"_g__25".
Definition __g__26 : ident := $"_g__26".
Definition __g__27 : ident := $"_g__27".
Definition __g__3 : ident := $"_g__3".
Definition __g__4 : ident := $"_g__4".
Definition __g__5 : ident := $"_g__5".
Definition __g__6 : ident := $"_g__6".
Definition __g__7 : ident := $"_g__7".
Definition __g__8 : ident := $"_g__8".
Definition __g__9 : ident := $"_g__9".
Definition _a : ident := $"a".
Definition _activeAreaIndex : ident := $"activeAreaIndex".
Definition _activeFlags : ident := $"activeFlags".
Definition _addr : ident := $"addr".
Definition _alloc_display_list : ident := $"alloc_display_list".
Definition _alpha : ident := $"alpha".
Definition _angle : ident := $"angle".
Definition _animAccel : ident := $"animAccel".
Definition _animFrame : ident := $"animFrame".
Definition _animFrameAccelAssist : ident := $"animFrameAccelAssist".
Definition _animID : ident := $"animID".
Definition _animInfo : ident := $"animInfo".
Definition _animTimer : ident := $"animTimer".
Definition _animYTrans : ident := $"animYTrans".
Definition _animYTransDivisor : ident := $"animYTransDivisor".
Definition _area : ident := $"area".
Definition _areaCenX : ident := $"areaCenX".
Definition _areaCenY : ident := $"areaCenY".
Definition _areaCenZ : ident := $"areaCenZ".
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
Definition _atan2s : ident := $"atan2s".
Definition _b : ident := $"b".
Definition _base : ident := $"base".
Definition _behavior : ident := $"behavior".
Definition _behaviorArg : ident := $"behaviorArg".
Definition _behaviorScript : ident := $"behaviorScript".
Definition _bhvDelayTimer : ident := $"bhvDelayTimer".
Definition _bhvStack : ident := $"bhvStack".
Definition _bhvStackIndex : ident := $"bhvStackIndex".
Definition _blue : ident := $"blue".
Definition _calc_tex_transition_radius : ident := $"calc_tex_transition_radius".
Definition _calc_tex_transition_time : ident := $"calc_tex_transition_time".
Definition _callContext : ident := $"callContext".
Definition _camera : ident := $"camera".
Definition _cameraToObject : ident := $"cameraToObject".
Definition _centerTransX : ident := $"centerTransX".
Definition _centerTransY : ident := $"centerTransY".
Definition _centerX : ident := $"centerX".
Definition _centerY : ident := $"centerY".
Definition _center_tex_transition_x : ident := $"center_tex_transition_x".
Definition _center_tex_transition_y : ident := $"center_tex_transition_y".
Definition _children : ident := $"children".
Definition _cmd : ident := $"cmd".
Definition _cn : ident := $"cn".
Definition _collidedObjInteractTypes : ident := $"collidedObjInteractTypes".
Definition _collidedObjs : ident := $"collidedObjs".
Definition _collisionData : ident := $"collisionData".
Definition _color : ident := $"color".
Definition _convert_tex_transition_angle_to_pos : ident := $"convert_tex_transition_angle_to_pos".
Definition _cs : ident := $"cs".
Definition _ct : ident := $"ct".
Definition _curAnim : ident := $"curAnim".
Definition _curBhvCommand : ident := $"curBhvCommand".
Definition _cutscene : ident := $"cutscene".
Definition _data : ident := $"data".
Definition _defMode : ident := $"defMode".
Definition _destArea : ident := $"destArea".
Definition _destLevel : ident := $"destLevel".
Definition _destNode : ident := $"destNode".
Definition _dialog : ident := $"dialog".
Definition _displacement : ident := $"displacement".
Definition _dl_draw_quad_verts_0123 : ident := $"dl_draw_quad_verts_0123".
Definition _dl_proj_mtx_fullscreen : ident := $"dl_proj_mtx_fullscreen".
Definition _dl_screen_transition_end : ident := $"dl_screen_transition_end".
Definition _dl_transition_color : ident := $"dl_transition_color".
Definition _dl_transition_draw_filled_region : ident := $"dl_transition_draw_filled_region".
Definition _dlist : ident := $"dlist".
Definition _dma : ident := $"dma".
Definition _doorStatus : ident := $"doorStatus".
Definition _dram : ident := $"dram".
Definition _endTexRadius : ident := $"endTexRadius".
Definition _endTexX : ident := $"endTexX".
Definition _endTexY : ident := $"endTexY".
Definition _endX : ident := $"endX".
Definition _endY : ident := $"endY".
Definition _fadeTimer : ident := $"fadeTimer".
Definition _fadeType : ident := $"fadeType".
Definition _filler1 : ident := $"filler1".
Definition _filler2 : ident := $"filler2".
Definition _fillrect : ident := $"fillrect".
Definition _flag : ident := $"flag".
Definition _flags : ident := $"flags".
Definition _fmt : ident := $"fmt".
Definition _fnNode : ident := $"fnNode".
Definition _focus : ident := $"focus".
Definition _force : ident := $"force".
Definition _force_structure_alignment : ident := $"force_structure_alignment".
Definition _func : ident := $"func".
Definition _g : ident := $"g".
Definition _gCurrentArea : ident := $"gCurrentArea".
Definition _gDisplayListHead : ident := $"gDisplayListHead".
Definition _gSineTable : ident := $"gSineTable".
Definition _geo_cannon_circle_base : ident := $"geo_cannon_circle_base".
Definition _gfx : ident := $"gfx".
Definition _graphNode : ident := $"graphNode".
Definition _green : ident := $"green".
Definition _header : ident := $"header".
Definition _height : ident := $"height".
Definition _hitboxDownOffset : ident := $"hitboxDownOffset".
Definition _hitboxHeight : ident := $"hitboxHeight".
Definition _hitboxRadius : ident := $"hitboxRadius".
Definition _hurtboxHeight : ident := $"hurtboxHeight".
Definition _hurtboxRadius : ident := $"hurtboxRadius".
Definition _id : ident := $"id".
Definition _index : ident := $"index".
Definition _instantWarps : ident := $"instantWarps".
Definition _len : ident := $"len".
Definition _length : ident := $"length".
Definition _line : ident := $"line".
Definition _load_tex_transition_vertex : ident := $"load_tex_transition_vertex".
Definition _loadtile : ident := $"loadtile".
Definition _loadtlut : ident := $"loadtlut".
Definition _lodscale : ident := $"lodscale".
Definition _loopEnd : ident := $"loopEnd".
Definition _loopStart : ident := $"loopStart".
Definition _lowerY : ident := $"lowerY".
Definition _macroObjects : ident := $"macroObjects".
Definition _main : ident := $"main".
Definition _make_tex_transition_vertex : ident := $"make_tex_transition_vertex".
Definition _make_vertex : ident := $"make_vertex".
Definition _masks : ident := $"masks".
Definition _maskt : ident := $"maskt".
Definition _mode : ident := $"mode".
Definition _model : ident := $"model".
Definition _ms : ident := $"ms".
Definition _mt : ident := $"mt".
Definition _mtx : ident := $"mtx".
Definition _musicParam : ident := $"musicParam".
Definition _musicParam2 : ident := $"musicParam2".
Definition _muxs0 : ident := $"muxs0".
Definition _muxs1 : ident := $"muxs1".
Definition _mw_index : ident := $"mw_index".
Definition _n : ident := $"n".
Definition _next : ident := $"next".
Definition _nextYaw : ident := $"nextYaw".
Definition _node : ident := $"node".
Definition _normal : ident := $"normal".
Definition _numCollidedObjs : ident := $"numCollidedObjs".
Definition _numViews : ident := $"numViews".
Definition _number : ident := $"number".
Definition _ob : ident := $"ob".
Definition _object : ident := $"object".
Definition _objectSpawnInfos : ident := $"objectSpawnInfos".
Definition _on : ident := $"on".
Definition _originOffset : ident := $"originOffset".
Definition _pad : ident := $"pad".
Definition _pad0 : ident := $"pad0".
Definition _pad1 : ident := $"pad1".
Definition _pad2 : ident := $"pad2".
Definition _paintingWarpNodes : ident := $"paintingWarpNodes".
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
Definition _radiusTime : ident := $"radiusTime".
Definition _rawData : ident := $"rawData".
Definition _red : ident := $"red".
Definition _render_cannon_circle_base : ident := $"render_cannon_circle_base".
Definition _render_fade_transition_from_color : ident := $"render_fade_transition_from_color".
Definition _render_fade_transition_into_color : ident := $"render_fade_transition_into_color".
Definition _render_screen_transition : ident := $"render_screen_transition".
Definition _render_textured_transition : ident := $"render_textured_transition".
Definition _reset : ident := $"reset".
Definition _respawnInfo : ident := $"respawnInfo".
Definition _respawnInfoType : ident := $"respawnInfoType".
Definition _result : ident := $"result".
Definition _room : ident := $"room".
Definition _round_float : ident := $"round_float".
Definition _s : ident := $"s".
Definition _sTextureTransitionID : ident := $"sTextureTransitionID".
Definition _sTransitionColorFadeCount : ident := $"sTransitionColorFadeCount".
Definition _sTransitionTextureFadeCount : ident := $"sTransitionTextureFadeCount".
Definition _scale : ident := $"scale".
Definition _segment : ident := $"segment".
Definition _set_and_reset_transition_fade_timer : ident := $"set_and_reset_transition_fade_timer".
Definition _set_transition_color_fade_alpha : ident := $"set_transition_color_fade_alpha".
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
Definition _sqrtf : ident := $"sqrtf".
Definition _sqrtfXY : ident := $"sqrtfXY".
Definition _startAngle : ident := $"startAngle".
Definition _startFrame : ident := $"startFrame".
Definition _startPos : ident := $"startPos".
Definition _startTexRadius : ident := $"startTexRadius".
Definition _startTexX : ident := $"startTexX".
Definition _startTexY : ident := $"startTexY".
Definition _startX : ident := $"startX".
Definition _startY : ident := $"startY".
Definition _strength : ident := $"strength".
Definition _surfaceRooms : ident := $"surfaceRooms".
Definition _t : ident := $"t".
Definition _tc : ident := $"tc".
Definition _terrainData : ident := $"terrainData".
Definition _terrainType : ident := $"terrainType".
Definition _texID : ident := $"texID".
Definition _texRadius : ident := $"texRadius".
Definition _texRadius1 : ident := $"texRadius1".
Definition _texRadius2 : ident := $"texRadius2".
Definition _texTimer : ident := $"texTimer".
Definition _texTransPos : ident := $"texTransPos".
Definition _texTransRadius : ident := $"texTransRadius".
Definition _texTransTime : ident := $"texTransTime".
Definition _texture : ident := $"texture".
Definition _texture_transition_bowser_half : ident := $"texture_transition_bowser_half".
Definition _texture_transition_circle_half : ident := $"texture_transition_circle_half".
Definition _texture_transition_mario : ident := $"texture_transition_mario".
Definition _texture_transition_star_half : ident := $"texture_transition_star_half".
Definition _th : ident := $"th".
Definition _throwMatrix : ident := $"throwMatrix".
Definition _tile : ident := $"tile".
Definition _time : ident := $"time".
Definition _tl : ident := $"tl".
Definition _tmem : ident := $"tmem".
Definition _transData : ident := $"transData".
Definition _transTexType : ident := $"transTexType".
Definition _transTime : ident := $"transTime".
Definition _transType : ident := $"transType".
Definition _transform : ident := $"transform".
Definition _tri : ident := $"tri".
Definition _tx : ident := $"tx".
Definition _ty : ident := $"ty".
Definition _type : ident := $"type".
Definition _unk00 : ident := $"unk00".
Definition _unk02 : ident := $"unk02".
Definition _unk04 : ident := $"unk04".
Definition _unk06 : ident := $"unk06".
Definition _unk08 : ident := $"unk08".
Definition _unk15 : ident := $"unk15".
Definition _unk4C : ident := $"unk4C".
Definition _unused : ident := $"unused".
Definition _unused1 : ident := $"unused1".
Definition _unused2 : ident := $"unused2".
Definition _unusedBoneCount : ident := $"unusedBoneCount".
Definition _unusedVec1 : ident := $"unusedVec1".
Definition _upperY : ident := $"upperY".
Definition _v : ident := $"v".
Definition _values : ident := $"values".
Definition _vertex1 : ident := $"vertex1".
Definition _vertex2 : ident := $"vertex2".
Definition _vertex3 : ident := $"vertex3".
Definition _vertex_transition_color : ident := $"vertex_transition_color".
Definition _verts : ident := $"verts".
Definition _views : ident := $"views".
Definition _w0 : ident := $"w0".
Definition _w1 : ident := $"w1".
Definition _warpNodes : ident := $"warpNodes".
Definition _wd : ident := $"wd".
Definition _whirlpools : ident := $"whirlpools".
Definition _width : ident := $"width".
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
Definition _yaw : ident := $"yaw".
Definition _z : ident := $"z".
Definition _zeroTimer : ident := $"zeroTimer".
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
Definition _t'26 : ident := 153%positive.
Definition _t'27 : ident := 154%positive.
Definition _t'28 : ident := 155%positive.
Definition _t'29 : ident := 156%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'30 : ident := 157%positive.
Definition _t'31 : ident := 158%positive.
Definition _t'32 : ident := 159%positive.
Definition _t'33 : ident := 160%positive.
Definition _t'34 : ident := 161%positive.
Definition _t'35 : ident := 162%positive.
Definition _t'36 : ident := 163%positive.
Definition _t'37 : ident := 164%positive.
Definition _t'38 : ident := 165%positive.
Definition _t'39 : ident := 166%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'40 : ident := 167%positive.
Definition _t'41 : ident := 168%positive.
Definition _t'42 : ident := 169%positive.
Definition _t'43 : ident := 170%positive.
Definition _t'44 : ident := 171%positive.
Definition _t'45 : ident := 172%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition v_gCurrentArea := {|
  gvar_info := (tptr (Tstruct _Area noattr));
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gSineTable := {|
  gvar_info := (tarray tfloat 5120);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_gDisplayListHead := {|
  gvar_info := (tptr (Tunion __305 noattr));
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_texture_transition_star_half := {|
  gvar_info := (tarray tuchar 2048);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_texture_transition_circle_half := {|
  gvar_info := (tarray tuchar 2048);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_texture_transition_mario := {|
  gvar_info := (tarray tuchar 4096);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_texture_transition_bowser_half := {|
  gvar_info := (tarray tuchar 2048);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_dl_proj_mtx_fullscreen := {|
  gvar_info := (tarray (Tunion $"_anon_131e7c54ee22" noattr) 7);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_dl_draw_quad_verts_0123 := {|
  gvar_info := (tarray (Tunion $"_anon_131e7c54ee22" noattr) 2);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_dl_screen_transition_end := {|
  gvar_info := (tarray (Tunion $"_anon_131e7c54ee22" noattr) 5);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_dl_transition_draw_filled_region := {|
  gvar_info := (tarray (Tunion $"_anon_131e7c54ee22" noattr) 5);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_sTransitionColorFadeCount := {|
  gvar_info := (tarray tuchar 4);
  gvar_init := (Init_int8 (Int.repr 0) :: Init_space 3 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_sTransitionTextureFadeCount := {|
  gvar_info := (tarray tushort 2);
  gvar_init := (Init_int16 (Int.repr 0) :: Init_space 2 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition f_set_and_reset_transition_fade_timer := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_fadeTimer, tschar) :: (_transTime, tuchar) :: nil);
  fn_vars := nil;
  fn_temps := ((_reset, tint) :: (_t'2, tuchar) :: (_t'1, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Sset _reset (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Ssequence
      (Sset _t'2
        (Ederef
          (Ebinop Oadd (Evar _sTransitionColorFadeCount (tarray tuchar 4))
            (Etempvar _fadeTimer tschar) (tptr tuchar)) tuchar))
      (Sassign
        (Ederef
          (Ebinop Oadd (Evar _sTransitionColorFadeCount (tarray tuchar 4))
            (Etempvar _fadeTimer tschar) (tptr tuchar)) tuchar)
        (Ebinop Oadd (Etempvar _t'2 tuchar) (Econst_int (Int.repr 1) tint)
          tint)))
    (Ssequence
      (Ssequence
        (Sset _t'1
          (Ederef
            (Ebinop Oadd (Evar _sTransitionColorFadeCount (tarray tuchar 4))
              (Etempvar _fadeTimer tschar) (tptr tuchar)) tuchar))
        (Sifthenelse (Ebinop Oeq (Etempvar _t'1 tuchar)
                       (Etempvar _transTime tuchar) tint)
          (Ssequence
            (Sassign
              (Ederef
                (Ebinop Oadd
                  (Evar _sTransitionColorFadeCount (tarray tuchar 4))
                  (Etempvar _fadeTimer tschar) (tptr tuchar)) tuchar)
              (Econst_int (Int.repr 0) tint))
            (Ssequence
              (Sassign
                (Ederef
                  (Ebinop Oadd
                    (Evar _sTransitionTextureFadeCount (tarray tushort 2))
                    (Etempvar _fadeTimer tschar) (tptr tushort)) tushort)
                (Econst_int (Int.repr 0) tint))
              (Sset _reset (Econst_int (Int.repr 1) tint))))
          Sskip))
      (Sreturn (Some (Etempvar _reset tint))))))
|}.

Definition f_set_transition_color_fade_alpha := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_fadeType, tschar) :: (_fadeTimer, tschar) ::
                (_transTime, tuchar) :: nil);
  fn_vars := nil;
  fn_temps := ((_time, tuchar) :: (_t'2, tuchar) :: (_t'1, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Sswitch (Etempvar _fadeType tschar)
    (LScons (Some 0)
      (Ssequence
        (Ssequence
          (Sset _t'2
            (Ederef
              (Ebinop Oadd
                (Evar _sTransitionColorFadeCount (tarray tuchar 4))
                (Etempvar _fadeTimer tschar) (tptr tuchar)) tuchar))
          (Sset _time
            (Ecast
              (Ebinop Oadd
                (Ebinop Odiv
                  (Ebinop Omul (Ecast (Etempvar _t'2 tuchar) tfloat)
                    (Econst_float (Float.of_bits (Int64.repr 4643176031446892544)) tdouble)
                    tdouble)
                  (Ecast
                    (Ebinop Osub (Etempvar _transTime tuchar)
                      (Econst_int (Int.repr 1) tint) tint) tfloat) tdouble)
                (Econst_float (Float.of_bits (Int64.repr 4602678819172646912)) tdouble)
                tdouble) tuchar)))
        Sbreak)
      (LScons (Some 1)
        (Ssequence
          (Ssequence
            (Sset _t'1
              (Ederef
                (Ebinop Oadd
                  (Evar _sTransitionColorFadeCount (tarray tuchar 4))
                  (Etempvar _fadeTimer tschar) (tptr tuchar)) tuchar))
            (Sset _time
              (Ecast
                (Ebinop Oadd
                  (Ebinop Omul
                    (Ebinop Osub
                      (Econst_float (Float.of_bits (Int64.repr 4607182418800017408)) tdouble)
                      (Ebinop Odiv (Etempvar _t'1 tuchar)
                        (Ecast
                          (Ebinop Osub (Etempvar _transTime tuchar)
                            (Econst_int (Int.repr 1) tint) tint) tfloat)
                        tfloat) tdouble)
                    (Econst_float (Float.of_bits (Int64.repr 4643176031446892544)) tdouble)
                    tdouble)
                  (Econst_float (Float.of_bits (Int64.repr 4602678819172646912)) tdouble)
                  tdouble) tuchar)))
          Sbreak)
        LSnil)))
  (Sreturn (Some (Etempvar _time tuchar))))
|}.

Definition f_vertex_transition_color := {|
  fn_return := (tptr (Tunion __219 noattr));
  fn_callconv := cc_default;
  fn_params := ((_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                (_alpha, tuchar) :: nil);
  fn_vars := nil;
  fn_temps := ((_verts, (tptr (Tunion __219 noattr))) :: (_r, tuchar) ::
               (_g, tuchar) :: (_b, tuchar) :: (_t'1, (tptr tvoid)) ::
               (_t'4, tuchar) :: (_t'3, tuchar) :: (_t'2, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _alloc_display_list (Tfunction (tuint :: nil) (tptr tvoid)
                                  cc_default))
      ((Ebinop Omul (Econst_int (Int.repr 4) tint)
         (Esizeof (Tunion __219 noattr) tuint) tuint) :: nil))
    (Sset _verts (Etempvar _t'1 (tptr tvoid))))
  (Ssequence
    (Ssequence
      (Sset _t'4
        (Efield
          (Ederef
            (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
            (Tstruct _WarpTransitionData noattr)) _red tuchar))
      (Sset _r (Ecast (Etempvar _t'4 tuchar) tuchar)))
    (Ssequence
      (Ssequence
        (Sset _t'3
          (Efield
            (Ederef
              (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
              (Tstruct _WarpTransitionData noattr)) _green tuchar))
        (Sset _g (Ecast (Etempvar _t'3 tuchar) tuchar)))
      (Ssequence
        (Ssequence
          (Sset _t'2
            (Efield
              (Ederef
                (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
                (Tstruct _WarpTransitionData noattr)) _blue tuchar))
          (Sset _b (Ecast (Etempvar _t'2 tuchar) tuchar)))
        (Ssequence
          (Sifthenelse (Ebinop One
                         (Etempvar _verts (tptr (Tunion __219 noattr)))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Ssequence
              (Scall None
                (Evar _make_vertex (Tfunction
                                     ((tptr (Tunion __219 noattr)) :: tint ::
                                      tshort :: tshort :: tshort :: tshort ::
                                      tshort :: tuchar :: tuchar :: tuchar ::
                                      tuchar :: nil) tvoid cc_default))
                ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Econst_int (Int.repr 0) tint) :: (Etempvar _r tuchar) ::
                 (Etempvar _g tuchar) :: (Etempvar _b tuchar) ::
                 (Etempvar _alpha tuchar) :: nil))
              (Ssequence
                (Scall None
                  (Evar _make_vertex (Tfunction
                                       ((tptr (Tunion __219 noattr)) ::
                                        tint :: tshort :: tshort :: tshort ::
                                        tshort :: tshort :: tuchar ::
                                        tuchar :: tuchar :: tuchar :: nil)
                                       tvoid cc_default))
                  ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                   (Econst_int (Int.repr 1) tint) ::
                   (Ebinop Osub (Econst_int (Int.repr 320) tint)
                     (Econst_int (Int.repr 0) tint) tint) ::
                   (Econst_int (Int.repr 0) tint) ::
                   (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                   (Econst_int (Int.repr 0) tint) ::
                   (Econst_int (Int.repr 0) tint) :: (Etempvar _r tuchar) ::
                   (Etempvar _g tuchar) :: (Etempvar _b tuchar) ::
                   (Etempvar _alpha tuchar) :: nil))
                (Ssequence
                  (Scall None
                    (Evar _make_vertex (Tfunction
                                         ((tptr (Tunion __219 noattr)) ::
                                          tint :: tshort :: tshort ::
                                          tshort :: tshort :: tshort ::
                                          tuchar :: tuchar :: tuchar ::
                                          tuchar :: nil) tvoid cc_default))
                    ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                     (Econst_int (Int.repr 2) tint) ::
                     (Ebinop Osub (Econst_int (Int.repr 320) tint)
                       (Econst_int (Int.repr 0) tint) tint) ::
                     (Econst_int (Int.repr 240) tint) ::
                     (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Etempvar _r tuchar) :: (Etempvar _g tuchar) ::
                     (Etempvar _b tuchar) :: (Etempvar _alpha tuchar) :: nil))
                  (Scall None
                    (Evar _make_vertex (Tfunction
                                         ((tptr (Tunion __219 noattr)) ::
                                          tint :: tshort :: tshort ::
                                          tshort :: tshort :: tshort ::
                                          tuchar :: tuchar :: tuchar ::
                                          tuchar :: nil) tvoid cc_default))
                    ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                     (Econst_int (Int.repr 3) tint) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Econst_int (Int.repr 240) tint) ::
                     (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Etempvar _r tuchar) :: (Etempvar _g tuchar) ::
                     (Etempvar _b tuchar) :: (Etempvar _alpha tuchar) :: nil)))))
            Sskip)
          (Sreturn (Some (Etempvar _verts (tptr (Tunion __219 noattr))))))))))
|}.

Definition f_dl_transition_color := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_fadeTimer, tschar) :: (_transTime, tuchar) ::
                (_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                (_alpha, tuchar) :: nil);
  fn_vars := nil;
  fn_temps := ((_verts, (tptr (Tunion __219 noattr))) ::
               (__g, (tptr (Tunion __305 noattr))) ::
               (__g__1, (tptr (Tunion __305 noattr))) ::
               (__g__2, (tptr (Tunion __305 noattr))) ::
               (__g__3, (tptr (Tunion __305 noattr))) ::
               (__g__4, (tptr (Tunion __305 noattr))) ::
               (__g__5, (tptr (Tunion __305 noattr))) :: (_t'8, tint) ::
               (_t'7, (tptr (Tunion __305 noattr))) ::
               (_t'6, (tptr (Tunion __305 noattr))) ::
               (_t'5, (tptr (Tunion __305 noattr))) ::
               (_t'4, (tptr (Tunion __305 noattr))) ::
               (_t'3, (tptr (Tunion __305 noattr))) ::
               (_t'2, (tptr (Tunion __305 noattr))) ::
               (_t'1, (tptr (Tunion __219 noattr))) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _vertex_transition_color (Tfunction
                                       ((tptr (Tstruct _WarpTransitionData noattr)) ::
                                        tuchar :: nil)
                                       (tptr (Tunion __219 noattr))
                                       cc_default))
      ((Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
       (Etempvar _alpha tuchar) :: nil))
    (Sset _verts (Etempvar _t'1 (tptr (Tunion __219 noattr)))))
  (Ssequence
    (Sifthenelse (Ebinop One (Etempvar _verts (tptr (Tunion __219 noattr)))
                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'2
                (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
              (Sassign (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                (Ebinop Oadd (Etempvar _t'2 (tptr (Tunion __305 noattr)))
                  (Econst_int (Int.repr 1) tint)
                  (tptr (Tunion __305 noattr)))))
            (Sset __g
              (Ecast (Etempvar _t'2 (tptr (Tunion __305 noattr)))
                (tptr (Tunion __305 noattr)))))
          (Ssequence
            (Sassign
              (Efield
                (Efield
                  (Ederef (Etempvar __g (tptr (Tunion __305 noattr)))
                    (Tunion __305 noattr)) _words (Tstruct __303 noattr)) _w0
                tuint)
              (Ebinop Oor
                (Ebinop Oor
                  (Ecast
                    (Ebinop Oshl
                      (Ebinop Oand
                        (Ecast (Econst_int (Int.repr 222) tint) tuint)
                        (Ebinop Osub
                          (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                            (Econst_int (Int.repr 8) tint) tint)
                          (Econst_int (Int.repr 1) tint) tint) tuint)
                      (Econst_int (Int.repr 24) tint) tuint) tuint)
                  (Ecast
                    (Ebinop Oshl
                      (Ebinop Oand
                        (Ecast (Econst_int (Int.repr 0) tint) tuint)
                        (Ebinop Osub
                          (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                            (Econst_int (Int.repr 8) tint) tint)
                          (Econst_int (Int.repr 1) tint) tint) tuint)
                      (Econst_int (Int.repr 16) tint) tuint) tuint) tuint)
                (Ecast
                  (Ebinop Oshl
                    (Ebinop Oand (Ecast (Econst_int (Int.repr 0) tint) tuint)
                      (Ebinop Osub
                        (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                          (Econst_int (Int.repr 16) tint) tint)
                        (Econst_int (Int.repr 1) tint) tint) tuint)
                    (Econst_int (Int.repr 0) tint) tuint) tuint) tuint))
            (Sassign
              (Efield
                (Efield
                  (Ederef (Etempvar __g (tptr (Tunion __305 noattr)))
                    (Tunion __305 noattr)) _words (Tstruct __303 noattr)) _w1
                tuint)
              (Ecast
                (Evar _dl_proj_mtx_fullscreen (tarray (Tunion __305 noattr) 0))
                tuint))))
        (Ssequence
          (Ssequence
            (Ssequence
              (Ssequence
                (Sset _t'3
                  (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                (Sassign
                  (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                  (Ebinop Oadd (Etempvar _t'3 (tptr (Tunion __305 noattr)))
                    (Econst_int (Int.repr 1) tint)
                    (tptr (Tunion __305 noattr)))))
              (Sset __g__1
                (Ecast (Etempvar _t'3 (tptr (Tunion __305 noattr)))
                  (tptr (Tunion __305 noattr)))))
            (Ssequence
              (Sassign
                (Efield
                  (Efield
                    (Ederef (Etempvar __g__1 (tptr (Tunion __305 noattr)))
                      (Tunion __305 noattr)) _words (Tstruct __303 noattr))
                  _w0 tuint)
                (Ebinop Oor
                  (Ecast
                    (Ebinop Oshl
                      (Ebinop Oand
                        (Ecast (Econst_int (Int.repr 252) tint) tuint)
                        (Ebinop Osub
                          (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                            (Econst_int (Int.repr 8) tint) tint)
                          (Econst_int (Int.repr 1) tint) tint) tuint)
                      (Econst_int (Int.repr 24) tint) tuint) tuint)
                  (Ecast
                    (Ebinop Oshl
                      (Ebinop Oand
                        (Ecast
                          (Ebinop Oor
                            (Ebinop Oor
                              (Ebinop Oor
                                (Ebinop Oor
                                  (Ecast
                                    (Ebinop Oshl
                                      (Ebinop Oand
                                        (Ecast
                                          (Econst_int (Int.repr 31) tint)
                                          tuint)
                                        (Ebinop Osub
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 1) tint)
                                            (Econst_int (Int.repr 4) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 20) tint) tuint)
                                    tuint)
                                  (Ecast
                                    (Ebinop Oshl
                                      (Ebinop Oand
                                        (Ecast
                                          (Econst_int (Int.repr 31) tint)
                                          tuint)
                                        (Ebinop Osub
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 1) tint)
                                            (Econst_int (Int.repr 5) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 15) tint) tuint)
                                    tuint) tuint)
                                (Ecast
                                  (Ebinop Oshl
                                    (Ebinop Oand
                                      (Ecast (Econst_int (Int.repr 7) tint)
                                        tuint)
                                      (Ebinop Osub
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 1) tint)
                                          (Econst_int (Int.repr 3) tint)
                                          tint)
                                        (Econst_int (Int.repr 1) tint) tint)
                                      tuint) (Econst_int (Int.repr 12) tint)
                                    tuint) tuint) tuint)
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast (Econst_int (Int.repr 7) tint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 3) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tuint) (Econst_int (Int.repr 9) tint)
                                  tuint) tuint) tuint)
                            (Ebinop Oor
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast (Econst_int (Int.repr 31) tint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 4) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tuint) (Econst_int (Int.repr 5) tint)
                                  tuint) tuint)
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast (Econst_int (Int.repr 31) tint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 5) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tuint) (Econst_int (Int.repr 0) tint)
                                  tuint) tuint) tuint) tuint) tuint)
                        (Ebinop Osub
                          (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                            (Econst_int (Int.repr 24) tint) tint)
                          (Econst_int (Int.repr 1) tint) tint) tuint)
                      (Econst_int (Int.repr 0) tint) tuint) tuint) tuint))
              (Sassign
                (Efield
                  (Efield
                    (Ederef (Etempvar __g__1 (tptr (Tunion __305 noattr)))
                      (Tunion __305 noattr)) _words (Tstruct __303 noattr))
                  _w1 tuint)
                (Ecast
                  (Ebinop Oor
                    (Ebinop Oor
                      (Ebinop Oor
                        (Ebinop Oor
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 31) tint) tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 4) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 28) tint) tuint) tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 4) tint) tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 3) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 15) tint) tuint) tuint)
                          tuint)
                        (Ecast
                          (Ebinop Oshl
                            (Ebinop Oand
                              (Ecast (Econst_int (Int.repr 7) tint) tuint)
                              (Ebinop Osub
                                (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                  (Econst_int (Int.repr 3) tint) tint)
                                (Econst_int (Int.repr 1) tint) tint) tuint)
                            (Econst_int (Int.repr 12) tint) tuint) tuint)
                        tuint)
                      (Ecast
                        (Ebinop Oshl
                          (Ebinop Oand
                            (Ecast (Econst_int (Int.repr 4) tint) tuint)
                            (Ebinop Osub
                              (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                (Econst_int (Int.repr 3) tint) tint)
                              (Econst_int (Int.repr 1) tint) tint) tuint)
                          (Econst_int (Int.repr 9) tint) tuint) tuint) tuint)
                    (Ebinop Oor
                      (Ebinop Oor
                        (Ebinop Oor
                          (Ebinop Oor
                            (Ebinop Oor
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast (Econst_int (Int.repr 31) tint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 4) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tuint) (Econst_int (Int.repr 24) tint)
                                  tuint) tuint)
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast (Econst_int (Int.repr 7) tint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 3) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tuint) (Econst_int (Int.repr 21) tint)
                                  tuint) tuint) tuint)
                            (Ecast
                              (Ebinop Oshl
                                (Ebinop Oand
                                  (Ecast (Econst_int (Int.repr 7) tint)
                                    tuint)
                                  (Ebinop Osub
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 3) tint) tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  tuint) (Econst_int (Int.repr 18) tint)
                                tuint) tuint) tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 4) tint) tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 3) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 6) tint) tuint) tuint)
                          tuint)
                        (Ecast
                          (Ebinop Oshl
                            (Ebinop Oand
                              (Ecast (Econst_int (Int.repr 7) tint) tuint)
                              (Ebinop Osub
                                (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                  (Econst_int (Int.repr 3) tint) tint)
                                (Econst_int (Int.repr 1) tint) tint) tuint)
                            (Econst_int (Int.repr 3) tint) tuint) tuint)
                        tuint)
                      (Ecast
                        (Ebinop Oshl
                          (Ebinop Oand
                            (Ecast (Econst_int (Int.repr 4) tint) tuint)
                            (Ebinop Osub
                              (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                (Econst_int (Int.repr 3) tint) tint)
                              (Econst_int (Int.repr 1) tint) tint) tuint)
                          (Econst_int (Int.repr 0) tint) tuint) tuint) tuint)
                    tuint) tuint))))
          (Ssequence
            (Ssequence
              (Ssequence
                (Ssequence
                  (Sset _t'4
                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                  (Sassign
                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                    (Ebinop Oadd (Etempvar _t'4 (tptr (Tunion __305 noattr)))
                      (Econst_int (Int.repr 1) tint)
                      (tptr (Tunion __305 noattr)))))
                (Sset __g__2
                  (Ecast (Etempvar _t'4 (tptr (Tunion __305 noattr)))
                    (tptr (Tunion __305 noattr)))))
              (Ssequence
                (Sassign
                  (Efield
                    (Efield
                      (Ederef (Etempvar __g__2 (tptr (Tunion __305 noattr)))
                        (Tunion __305 noattr)) _words (Tstruct __303 noattr))
                    _w0 tuint)
                  (Ebinop Oor
                    (Ebinop Oor
                      (Ecast
                        (Ebinop Oshl
                          (Ebinop Oand
                            (Ecast (Econst_int (Int.repr 226) tint) tuint)
                            (Ebinop Osub
                              (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                (Econst_int (Int.repr 8) tint) tint)
                              (Econst_int (Int.repr 1) tint) tint) tuint)
                          (Econst_int (Int.repr 24) tint) tuint) tuint)
                      (Ecast
                        (Ebinop Oshl
                          (Ebinop Oand
                            (Ecast
                              (Ebinop Osub
                                (Ebinop Osub (Econst_int (Int.repr 32) tint)
                                  (Econst_int (Int.repr 3) tint) tint)
                                (Econst_int (Int.repr 29) tint) tint) tuint)
                            (Ebinop Osub
                              (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                (Econst_int (Int.repr 8) tint) tint)
                              (Econst_int (Int.repr 1) tint) tint) tuint)
                          (Econst_int (Int.repr 8) tint) tuint) tuint) tuint)
                    (Ecast
                      (Ebinop Oshl
                        (Ebinop Oand
                          (Ecast
                            (Ebinop Osub (Econst_int (Int.repr 29) tint)
                              (Econst_int (Int.repr 1) tint) tint) tuint)
                          (Ebinop Osub
                            (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                              (Econst_int (Int.repr 8) tint) tint)
                            (Econst_int (Int.repr 1) tint) tint) tuint)
                        (Econst_int (Int.repr 0) tint) tuint) tuint) tuint))
                (Sassign
                  (Efield
                    (Efield
                      (Ederef (Etempvar __g__2 (tptr (Tunion __305 noattr)))
                        (Tunion __305 noattr)) _words (Tstruct __303 noattr))
                    _w1 tuint)
                  (Ecast
                    (Ebinop Oor
                      (Ebinop Oor
                        (Ebinop Oor
                          (Ebinop Oor
                            (Ebinop Oor
                              (Ebinop Oor
                                (Ebinop Oor
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Econst_int (Int.repr 8) tint)
                                        (Econst_int (Int.repr 64) tint) tint)
                                      (Econst_int (Int.repr 256) tint) tint)
                                    (Econst_int (Int.repr 128) tint) tint)
                                  (Econst_int (Int.repr 16384) tint) tint)
                                (Econst_int (Int.repr 0) tint) tint)
                              (Ebinop Oshl (Econst_int (Int.repr 0) tint)
                                (Econst_int (Int.repr 30) tint) tint) tint)
                            (Ebinop Oshl (Econst_int (Int.repr 0) tint)
                              (Econst_int (Int.repr 26) tint) tint) tint)
                          (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                            (Econst_int (Int.repr 22) tint) tint) tint)
                        (Ebinop Oshl (Econst_int (Int.repr 0) tint)
                          (Econst_int (Int.repr 18) tint) tint) tint)
                      (Ebinop Oor
                        (Ebinop Oor
                          (Ebinop Oor
                            (Ebinop Oor
                              (Ebinop Oor
                                (Ebinop Oor
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Econst_int (Int.repr 8) tint)
                                        (Econst_int (Int.repr 64) tint) tint)
                                      (Econst_int (Int.repr 256) tint) tint)
                                    (Econst_int (Int.repr 128) tint) tint)
                                  (Econst_int (Int.repr 16384) tint) tint)
                                (Econst_int (Int.repr 0) tint) tint)
                              (Ebinop Oshl (Econst_int (Int.repr 0) tint)
                                (Econst_int (Int.repr 28) tint) tint) tint)
                            (Ebinop Oshl (Econst_int (Int.repr 0) tint)
                              (Econst_int (Int.repr 24) tint) tint) tint)
                          (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                            (Econst_int (Int.repr 20) tint) tint) tint)
                        (Ebinop Oshl (Econst_int (Int.repr 0) tint)
                          (Econst_int (Int.repr 16) tint) tint) tint) tint)
                    tuint))))
            (Ssequence
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sset _t'5
                      (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                    (Sassign
                      (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                      (Ebinop Oadd
                        (Etempvar _t'5 (tptr (Tunion __305 noattr)))
                        (Econst_int (Int.repr 1) tint)
                        (tptr (Tunion __305 noattr)))))
                  (Sset __g__3
                    (Ecast (Etempvar _t'5 (tptr (Tunion __305 noattr)))
                      (tptr (Tunion __305 noattr)))))
                (Ssequence
                  (Sassign
                    (Efield
                      (Efield
                        (Ederef
                          (Etempvar __g__3 (tptr (Tunion __305 noattr)))
                          (Tunion __305 noattr)) _words
                        (Tstruct __303 noattr)) _w0 tuint)
                    (Ebinop Oor
                      (Ebinop Oor
                        (Ecast
                          (Ebinop Oshl
                            (Ebinop Oand
                              (Ecast (Econst_int (Int.repr 1) tint) tuint)
                              (Ebinop Osub
                                (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                  (Econst_int (Int.repr 8) tint) tint)
                                (Econst_int (Int.repr 1) tint) tint) tuint)
                            (Econst_int (Int.repr 24) tint) tuint) tuint)
                        (Ecast
                          (Ebinop Oshl
                            (Ebinop Oand
                              (Ecast (Econst_int (Int.repr 4) tint) tuint)
                              (Ebinop Osub
                                (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                  (Econst_int (Int.repr 8) tint) tint)
                                (Econst_int (Int.repr 1) tint) tint) tuint)
                            (Econst_int (Int.repr 12) tint) tuint) tuint)
                        tuint)
                      (Ecast
                        (Ebinop Oshl
                          (Ebinop Oand
                            (Ecast
                              (Ebinop Oadd (Econst_int (Int.repr 0) tint)
                                (Econst_int (Int.repr 4) tint) tint) tuint)
                            (Ebinop Osub
                              (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                (Econst_int (Int.repr 7) tint) tint)
                              (Econst_int (Int.repr 1) tint) tint) tuint)
                          (Econst_int (Int.repr 1) tint) tuint) tuint) tuint))
                  (Sassign
                    (Efield
                      (Efield
                        (Ederef
                          (Etempvar __g__3 (tptr (Tunion __305 noattr)))
                          (Tunion __305 noattr)) _words
                        (Tstruct __303 noattr)) _w1 tuint)
                    (Ecast
                      (Ecast (Etempvar _verts (tptr (Tunion __219 noattr)))
                        tuint) tuint))))
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'6
                        (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                      (Sassign
                        (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                        (Ebinop Oadd
                          (Etempvar _t'6 (tptr (Tunion __305 noattr)))
                          (Econst_int (Int.repr 1) tint)
                          (tptr (Tunion __305 noattr)))))
                    (Sset __g__4
                      (Ecast (Etempvar _t'6 (tptr (Tunion __305 noattr)))
                        (tptr (Tunion __305 noattr)))))
                  (Ssequence
                    (Sassign
                      (Efield
                        (Efield
                          (Ederef
                            (Etempvar __g__4 (tptr (Tunion __305 noattr)))
                            (Tunion __305 noattr)) _words
                          (Tstruct __303 noattr)) _w0 tuint)
                      (Ebinop Oor
                        (Ebinop Oor
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 222) tint)
                                  tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 8) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 24) tint) tuint) tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 0) tint) tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 8) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 16) tint) tuint) tuint)
                          tuint)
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
                            (Etempvar __g__4 (tptr (Tunion __305 noattr)))
                            (Tunion __305 noattr)) _words
                          (Tstruct __303 noattr)) _w1 tuint)
                      (Ecast
                        (Evar _dl_draw_quad_verts_0123 (tarray (Tunion __305 noattr) 0))
                        tuint))))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'7
                        (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                      (Sassign
                        (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                        (Ebinop Oadd
                          (Etempvar _t'7 (tptr (Tunion __305 noattr)))
                          (Econst_int (Int.repr 1) tint)
                          (tptr (Tunion __305 noattr)))))
                    (Sset __g__5
                      (Ecast (Etempvar _t'7 (tptr (Tunion __305 noattr)))
                        (tptr (Tunion __305 noattr)))))
                  (Ssequence
                    (Sassign
                      (Efield
                        (Efield
                          (Ederef
                            (Etempvar __g__5 (tptr (Tunion __305 noattr)))
                            (Tunion __305 noattr)) _words
                          (Tstruct __303 noattr)) _w0 tuint)
                      (Ebinop Oor
                        (Ebinop Oor
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 222) tint)
                                  tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 8) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 24) tint) tuint) tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast (Econst_int (Int.repr 0) tint) tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 8) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 16) tint) tuint) tuint)
                          tuint)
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
                            (Etempvar __g__5 (tptr (Tunion __305 noattr)))
                            (Tunion __305 noattr)) _words
                          (Tstruct __303 noattr)) _w1 tuint)
                      (Ecast
                        (Evar _dl_screen_transition_end (tarray (Tunion __305 noattr) 0))
                        tuint)))))))))
      Sskip)
    (Ssequence
      (Scall (Some _t'8)
        (Evar _set_and_reset_transition_fade_timer (Tfunction
                                                     (tschar :: tuchar ::
                                                      nil) tint cc_default))
        ((Etempvar _fadeTimer tschar) :: (Etempvar _transTime tuchar) :: nil))
      (Sreturn (Some (Etempvar _t'8 tint))))))
|}.

Definition f_render_fade_transition_from_color := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_fadeTimer, tschar) :: (_transTime, tuchar) ::
                (_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_alpha, tuchar) :: (_t'2, tint) :: (_t'1, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _set_transition_color_fade_alpha (Tfunction
                                               (tschar :: tschar :: tuchar ::
                                                nil) tuchar cc_default))
      ((Econst_int (Int.repr 1) tint) :: (Etempvar _fadeTimer tschar) ::
       (Etempvar _transTime tuchar) :: nil))
    (Sset _alpha (Ecast (Etempvar _t'1 tuchar) tuchar)))
  (Ssequence
    (Scall (Some _t'2)
      (Evar _dl_transition_color (Tfunction
                                   (tschar :: tuchar ::
                                    (tptr (Tstruct _WarpTransitionData noattr)) ::
                                    tuchar :: nil) tint cc_default))
      ((Etempvar _fadeTimer tschar) :: (Etempvar _transTime tuchar) ::
       (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
       (Etempvar _alpha tuchar) :: nil))
    (Sreturn (Some (Etempvar _t'2 tint)))))
|}.

Definition f_render_fade_transition_into_color := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_fadeTimer, tschar) :: (_transTime, tuchar) ::
                (_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_alpha, tuchar) :: (_t'2, tint) :: (_t'1, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _set_transition_color_fade_alpha (Tfunction
                                               (tschar :: tschar :: tuchar ::
                                                nil) tuchar cc_default))
      ((Econst_int (Int.repr 0) tint) :: (Etempvar _fadeTimer tschar) ::
       (Etempvar _transTime tuchar) :: nil))
    (Sset _alpha (Ecast (Etempvar _t'1 tuchar) tuchar)))
  (Ssequence
    (Scall (Some _t'2)
      (Evar _dl_transition_color (Tfunction
                                   (tschar :: tuchar ::
                                    (tptr (Tstruct _WarpTransitionData noattr)) ::
                                    tuchar :: nil) tint cc_default))
      ((Etempvar _fadeTimer tschar) :: (Etempvar _transTime tuchar) ::
       (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
       (Etempvar _alpha tuchar) :: nil))
    (Sreturn (Some (Etempvar _t'2 tint)))))
|}.

Definition f_calc_tex_transition_radius := {|
  fn_return := tshort;
  fn_callconv := cc_default;
  fn_params := ((_fadeTimer, tschar) :: (_transTime, tschar) ::
                (_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_texRadius, tfloat) :: (_radiusTime, tfloat) ::
               (_result, tfloat) :: (_t'4, tshort) :: (_t'3, tshort) ::
               (_t'2, tuchar) :: (_t'1, tshort) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'3
      (Efield
        (Ederef
          (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
          (Tstruct _WarpTransitionData noattr)) _endTexRadius tshort))
    (Ssequence
      (Sset _t'4
        (Efield
          (Ederef
            (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
            (Tstruct _WarpTransitionData noattr)) _startTexRadius tshort))
      (Sset _texRadius
        (Ecast
          (Ebinop Osub (Etempvar _t'3 tshort) (Etempvar _t'4 tshort) tint)
          tfloat))))
  (Ssequence
    (Ssequence
      (Sset _t'2
        (Ederef
          (Ebinop Oadd (Evar _sTransitionColorFadeCount (tarray tuchar 4))
            (Etempvar _fadeTimer tschar) (tptr tuchar)) tuchar))
      (Sset _radiusTime
        (Ebinop Odiv
          (Ebinop Omul (Etempvar _t'2 tuchar) (Etempvar _texRadius tfloat)
            tfloat)
          (Ecast
            (Ebinop Osub (Etempvar _transTime tschar)
              (Econst_int (Int.repr 1) tint) tint) tfloat) tfloat)))
    (Ssequence
      (Ssequence
        (Sset _t'1
          (Efield
            (Ederef
              (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
              (Tstruct _WarpTransitionData noattr)) _startTexRadius tshort))
        (Sset _result
          (Ebinop Oadd (Etempvar _t'1 tshort) (Etempvar _radiusTime tfloat)
            tfloat)))
      (Sreturn (Some (Ecast
                       (Ebinop Oadd (Etempvar _result tfloat)
                         (Econst_float (Float.of_bits (Int64.repr 4602678819172646912)) tdouble)
                         tdouble) tshort))))))
|}.

Definition f_calc_tex_transition_time := {|
  fn_return := tfloat;
  fn_callconv := cc_default;
  fn_params := ((_fadeTimer, tschar) :: (_transTime, tschar) ::
                (_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_startX, tfloat) :: (_startY, tfloat) :: (_endX, tfloat) ::
               (_endY, tfloat) :: (_sqrtfXY, tfloat) :: (_result, tfloat) ::
               (_t'1, tfloat) :: (_t'6, tshort) :: (_t'5, tshort) ::
               (_t'4, tshort) :: (_t'3, tshort) :: (_t'2, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'6
      (Efield
        (Ederef
          (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
          (Tstruct _WarpTransitionData noattr)) _startTexX tshort))
    (Sset _startX (Ecast (Etempvar _t'6 tshort) tfloat)))
  (Ssequence
    (Ssequence
      (Sset _t'5
        (Efield
          (Ederef
            (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
            (Tstruct _WarpTransitionData noattr)) _startTexY tshort))
      (Sset _startY (Ecast (Etempvar _t'5 tshort) tfloat)))
    (Ssequence
      (Ssequence
        (Sset _t'4
          (Efield
            (Ederef
              (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
              (Tstruct _WarpTransitionData noattr)) _endTexX tshort))
        (Sset _endX (Ecast (Etempvar _t'4 tshort) tfloat)))
      (Ssequence
        (Ssequence
          (Sset _t'3
            (Efield
              (Ederef
                (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
                (Tstruct _WarpTransitionData noattr)) _endTexY tshort))
          (Sset _endY (Ecast (Etempvar _t'3 tshort) tfloat)))
        (Ssequence
          (Ssequence
            (Scall (Some _t'1)
              (Evar _sqrtf (Tfunction (tfloat :: nil) tfloat cc_default))
              ((Ebinop Oadd
                 (Ebinop Omul
                   (Ebinop Osub (Etempvar _startX tfloat)
                     (Etempvar _endX tfloat) tfloat)
                   (Ebinop Osub (Etempvar _startX tfloat)
                     (Etempvar _endX tfloat) tfloat) tfloat)
                 (Ebinop Omul
                   (Ebinop Osub (Etempvar _startY tfloat)
                     (Etempvar _endY tfloat) tfloat)
                   (Ebinop Osub (Etempvar _startY tfloat)
                     (Etempvar _endY tfloat) tfloat) tfloat) tfloat) :: nil))
            (Sset _sqrtfXY (Etempvar _t'1 tfloat)))
          (Ssequence
            (Ssequence
              (Sset _t'2
                (Ederef
                  (Ebinop Oadd
                    (Evar _sTransitionColorFadeCount (tarray tuchar 4))
                    (Etempvar _fadeTimer tschar) (tptr tuchar)) tuchar))
              (Sset _result
                (Ebinop Odiv
                  (Ebinop Omul (Ecast (Etempvar _t'2 tuchar) tfloat)
                    (Etempvar _sqrtfXY tfloat) tfloat)
                  (Ecast
                    (Ebinop Osub (Etempvar _transTime tschar)
                      (Econst_int (Int.repr 1) tint) tint) tfloat) tfloat)))
            (Sreturn (Some (Etempvar _result tfloat)))))))))
|}.

Definition f_convert_tex_transition_angle_to_pos := {|
  fn_return := tushort;
  fn_callconv := cc_default;
  fn_params := ((_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_x, tfloat) :: (_y, tfloat) :: (_t'1, tshort) ::
               (_t'5, tshort) :: (_t'4, tshort) :: (_t'3, tshort) ::
               (_t'2, tshort) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'4
      (Efield
        (Ederef
          (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
          (Tstruct _WarpTransitionData noattr)) _endTexX tshort))
    (Ssequence
      (Sset _t'5
        (Efield
          (Ederef
            (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
            (Tstruct _WarpTransitionData noattr)) _startTexX tshort))
      (Sset _x
        (Ecast
          (Ebinop Osub (Etempvar _t'4 tshort) (Etempvar _t'5 tshort) tint)
          tfloat))))
  (Ssequence
    (Ssequence
      (Sset _t'2
        (Efield
          (Ederef
            (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
            (Tstruct _WarpTransitionData noattr)) _endTexY tshort))
      (Ssequence
        (Sset _t'3
          (Efield
            (Ederef
              (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
              (Tstruct _WarpTransitionData noattr)) _startTexY tshort))
        (Sset _y
          (Ecast
            (Ebinop Osub (Etempvar _t'2 tshort) (Etempvar _t'3 tshort) tint)
            tfloat))))
    (Ssequence
      (Scall (Some _t'1)
        (Evar _atan2s (Tfunction (tfloat :: tfloat :: nil) tshort cc_default))
        ((Etempvar _x tfloat) :: (Etempvar _y tfloat) :: nil))
      (Sreturn (Some (Etempvar _t'1 tshort))))))
|}.

Definition f_center_tex_transition_x := {|
  fn_return := tshort;
  fn_callconv := cc_default;
  fn_params := ((_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                (_texTransTime, tfloat) :: (_texTransPos, tushort) :: nil);
  fn_vars := nil;
  fn_temps := ((_x, tfloat) :: (_t'2, tfloat) :: (_t'1, tshort) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'1
      (Efield
        (Ederef
          (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
          (Tstruct _WarpTransitionData noattr)) _startTexX tshort))
    (Ssequence
      (Sset _t'2
        (Ederef
          (Ebinop Oadd
            (Ebinop Oadd (Evar _gSineTable (tarray tfloat 0))
              (Econst_int (Int.repr 1024) tint) (tptr tfloat))
            (Ebinop Oshr (Ecast (Etempvar _texTransPos tushort) tushort)
              (Econst_int (Int.repr 4) tint) tint) (tptr tfloat)) tfloat))
      (Sset _x
        (Ebinop Oadd (Etempvar _t'1 tshort)
          (Ebinop Omul (Etempvar _t'2 tfloat) (Etempvar _texTransTime tfloat)
            tfloat) tfloat))))
  (Sreturn (Some (Ecast
                   (Ebinop Oadd (Etempvar _x tfloat)
                     (Econst_float (Float.of_bits (Int64.repr 4602678819172646912)) tdouble)
                     tdouble) tshort))))
|}.

Definition f_center_tex_transition_y := {|
  fn_return := tshort;
  fn_callconv := cc_default;
  fn_params := ((_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                (_texTransTime, tfloat) :: (_texTransPos, tushort) :: nil);
  fn_vars := nil;
  fn_temps := ((_y, tfloat) :: (_t'2, tfloat) :: (_t'1, tshort) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'1
      (Efield
        (Ederef
          (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
          (Tstruct _WarpTransitionData noattr)) _startTexY tshort))
    (Ssequence
      (Sset _t'2
        (Ederef
          (Ebinop Oadd (Evar _gSineTable (tarray tfloat 0))
            (Ebinop Oshr (Ecast (Etempvar _texTransPos tushort) tushort)
              (Econst_int (Int.repr 4) tint) tint) (tptr tfloat)) tfloat))
      (Sset _y
        (Ebinop Oadd (Etempvar _t'1 tshort)
          (Ebinop Omul (Etempvar _t'2 tfloat) (Etempvar _texTransTime tfloat)
            tfloat) tfloat))))
  (Sreturn (Some (Ecast
                   (Ebinop Oadd (Etempvar _y tfloat)
                     (Econst_float (Float.of_bits (Int64.repr 4602678819172646912)) tdouble)
                     tdouble) tshort))))
|}.

Definition f_make_tex_transition_vertex := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_verts, (tptr (Tunion __219 noattr))) :: (_n, tint) ::
                (_fadeTimer, tschar) ::
                (_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                (_centerTransX, tshort) :: (_centerTransY, tshort) ::
                (_texRadius1, tshort) :: (_texRadius2, tshort) ::
                (_tx, tshort) :: (_ty, tshort) :: nil);
  fn_vars := nil;
  fn_temps := ((_r, tuchar) :: (_g, tuchar) :: (_b, tuchar) ::
               (_zeroTimer, tushort) :: (_centerX, tfloat) ::
               (_centerY, tfloat) :: (_x, tshort) :: (_y, tshort) ::
               (_t'2, tshort) :: (_t'1, tshort) :: (_t'10, tuchar) ::
               (_t'9, tuchar) :: (_t'8, tuchar) :: (_t'7, tushort) ::
               (_t'6, tfloat) :: (_t'5, tfloat) :: (_t'4, tfloat) ::
               (_t'3, tfloat) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'10
      (Efield
        (Ederef
          (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
          (Tstruct _WarpTransitionData noattr)) _red tuchar))
    (Sset _r (Ecast (Etempvar _t'10 tuchar) tuchar)))
  (Ssequence
    (Ssequence
      (Sset _t'9
        (Efield
          (Ederef
            (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
            (Tstruct _WarpTransitionData noattr)) _green tuchar))
      (Sset _g (Ecast (Etempvar _t'9 tuchar) tuchar)))
    (Ssequence
      (Ssequence
        (Sset _t'8
          (Efield
            (Ederef
              (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
              (Tstruct _WarpTransitionData noattr)) _blue tuchar))
        (Sset _b (Ecast (Etempvar _t'8 tuchar) tuchar)))
      (Ssequence
        (Ssequence
          (Sset _t'7
            (Ederef
              (Ebinop Oadd
                (Evar _sTransitionTextureFadeCount (tarray tushort 2))
                (Etempvar _fadeTimer tschar) (tptr tushort)) tushort))
          (Sset _zeroTimer (Ecast (Etempvar _t'7 tushort) tushort)))
        (Ssequence
          (Ssequence
            (Sset _t'5
              (Ederef
                (Ebinop Oadd
                  (Ebinop Oadd (Evar _gSineTable (tarray tfloat 0))
                    (Econst_int (Int.repr 1024) tint) (tptr tfloat))
                  (Ebinop Oshr (Ecast (Etempvar _zeroTimer tushort) tushort)
                    (Econst_int (Int.repr 4) tint) tint) (tptr tfloat))
                tfloat))
            (Ssequence
              (Sset _t'6
                (Ederef
                  (Ebinop Oadd (Evar _gSineTable (tarray tfloat 0))
                    (Ebinop Oshr
                      (Ecast (Etempvar _zeroTimer tushort) tushort)
                      (Econst_int (Int.repr 4) tint) tint) (tptr tfloat))
                  tfloat))
              (Sset _centerX
                (Ebinop Oadd
                  (Ebinop Osub
                    (Ebinop Omul (Etempvar _texRadius1 tshort)
                      (Etempvar _t'5 tfloat) tfloat)
                    (Ebinop Omul (Etempvar _texRadius2 tshort)
                      (Etempvar _t'6 tfloat) tfloat) tfloat)
                  (Etempvar _centerTransX tshort) tfloat))))
          (Ssequence
            (Ssequence
              (Sset _t'3
                (Ederef
                  (Ebinop Oadd (Evar _gSineTable (tarray tfloat 0))
                    (Ebinop Oshr
                      (Ecast (Etempvar _zeroTimer tushort) tushort)
                      (Econst_int (Int.repr 4) tint) tint) (tptr tfloat))
                  tfloat))
              (Ssequence
                (Sset _t'4
                  (Ederef
                    (Ebinop Oadd
                      (Ebinop Oadd (Evar _gSineTable (tarray tfloat 0))
                        (Econst_int (Int.repr 1024) tint) (tptr tfloat))
                      (Ebinop Oshr
                        (Ecast (Etempvar _zeroTimer tushort) tushort)
                        (Econst_int (Int.repr 4) tint) tint) (tptr tfloat))
                    tfloat))
                (Sset _centerY
                  (Ebinop Oadd
                    (Ebinop Oadd
                      (Ebinop Omul (Etempvar _texRadius1 tshort)
                        (Etempvar _t'3 tfloat) tfloat)
                      (Ebinop Omul (Etempvar _texRadius2 tshort)
                        (Etempvar _t'4 tfloat) tfloat) tfloat)
                    (Etempvar _centerTransY tshort) tfloat))))
            (Ssequence
              (Ssequence
                (Scall (Some _t'1)
                  (Evar _round_float (Tfunction (tfloat :: nil) tshort
                                       cc_default))
                  ((Etempvar _centerX tfloat) :: nil))
                (Sset _x (Ecast (Etempvar _t'1 tshort) tshort)))
              (Ssequence
                (Ssequence
                  (Scall (Some _t'2)
                    (Evar _round_float (Tfunction (tfloat :: nil) tshort
                                         cc_default))
                    ((Etempvar _centerY tfloat) :: nil))
                  (Sset _y (Ecast (Etempvar _t'2 tshort) tshort)))
                (Scall None
                  (Evar _make_vertex (Tfunction
                                       ((tptr (Tunion __219 noattr)) ::
                                        tint :: tshort :: tshort :: tshort ::
                                        tshort :: tshort :: tuchar ::
                                        tuchar :: tuchar :: tuchar :: nil)
                                       tvoid cc_default))
                  ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                   (Etempvar _n tint) :: (Etempvar _x tshort) ::
                   (Etempvar _y tshort) ::
                   (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                   (Ebinop Omul (Etempvar _tx tshort)
                     (Econst_int (Int.repr 32) tint) tint) ::
                   (Ebinop Omul (Etempvar _ty tshort)
                     (Econst_int (Int.repr 32) tint) tint) ::
                   (Etempvar _r tuchar) :: (Etempvar _g tuchar) ::
                   (Etempvar _b tuchar) ::
                   (Econst_int (Int.repr 255) tint) :: nil))))))))))
|}.

Definition f_load_tex_transition_vertex := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_verts, (tptr (Tunion __219 noattr))) ::
                (_fadeTimer, tschar) ::
                (_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                (_centerTransX, tshort) :: (_centerTransY, tshort) ::
                (_texTransRadius, tshort) :: (_transTexType, tschar) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sswitch (Etempvar _transTexType tschar)
    (LScons (Some 0)
      (Ssequence
        (Scall None
          (Evar _make_tex_transition_vertex (Tfunction
                                              ((tptr (Tunion __219 noattr)) ::
                                               tint :: tschar ::
                                               (tptr (Tstruct _WarpTransitionData noattr)) ::
                                               tshort :: tshort :: tshort ::
                                               tshort :: tshort :: tshort ::
                                               nil) tvoid cc_default))
          ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
           (Econst_int (Int.repr 0) tint) :: (Etempvar _fadeTimer tschar) ::
           (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
           (Etempvar _centerTransX tshort) ::
           (Etempvar _centerTransY tshort) ::
           (Eunop Oneg (Etempvar _texTransRadius tshort) tint) ::
           (Eunop Oneg (Etempvar _texTransRadius tshort) tint) ::
           (Eunop Oneg (Econst_int (Int.repr 31) tint) tint) ::
           (Econst_int (Int.repr 63) tint) :: nil))
        (Ssequence
          (Scall None
            (Evar _make_tex_transition_vertex (Tfunction
                                                ((tptr (Tunion __219 noattr)) ::
                                                 tint :: tschar ::
                                                 (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                 tshort :: tshort ::
                                                 tshort :: tshort ::
                                                 tshort :: tshort :: nil)
                                                tvoid cc_default))
            ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
             (Econst_int (Int.repr 1) tint) ::
             (Etempvar _fadeTimer tschar) ::
             (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
             (Etempvar _centerTransX tshort) ::
             (Etempvar _centerTransY tshort) ::
             (Etempvar _texTransRadius tshort) ::
             (Eunop Oneg (Etempvar _texTransRadius tshort) tint) ::
             (Econst_int (Int.repr 31) tint) ::
             (Econst_int (Int.repr 63) tint) :: nil))
          (Ssequence
            (Scall None
              (Evar _make_tex_transition_vertex (Tfunction
                                                  ((tptr (Tunion __219 noattr)) ::
                                                   tint :: tschar ::
                                                   (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                   tshort :: tshort ::
                                                   tshort :: tshort ::
                                                   tshort :: tshort :: nil)
                                                  tvoid cc_default))
              ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
               (Econst_int (Int.repr 2) tint) ::
               (Etempvar _fadeTimer tschar) ::
               (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
               (Etempvar _centerTransX tshort) ::
               (Etempvar _centerTransY tshort) ::
               (Etempvar _texTransRadius tshort) ::
               (Etempvar _texTransRadius tshort) ::
               (Econst_int (Int.repr 31) tint) ::
               (Econst_int (Int.repr 0) tint) :: nil))
            (Ssequence
              (Scall None
                (Evar _make_tex_transition_vertex (Tfunction
                                                    ((tptr (Tunion __219 noattr)) ::
                                                     tint :: tschar ::
                                                     (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                     tshort :: tshort ::
                                                     tshort :: tshort ::
                                                     tshort :: tshort :: nil)
                                                    tvoid cc_default))
                ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                 (Econst_int (Int.repr 3) tint) ::
                 (Etempvar _fadeTimer tschar) ::
                 (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                 (Etempvar _centerTransX tshort) ::
                 (Etempvar _centerTransY tshort) ::
                 (Eunop Oneg (Etempvar _texTransRadius tshort) tint) ::
                 (Etempvar _texTransRadius tshort) ::
                 (Eunop Oneg (Econst_int (Int.repr 31) tint) tint) ::
                 (Econst_int (Int.repr 0) tint) :: nil))
              Sbreak))))
      (LScons (Some 1)
        (Ssequence
          (Scall None
            (Evar _make_tex_transition_vertex (Tfunction
                                                ((tptr (Tunion __219 noattr)) ::
                                                 tint :: tschar ::
                                                 (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                 tshort :: tshort ::
                                                 tshort :: tshort ::
                                                 tshort :: tshort :: nil)
                                                tvoid cc_default))
            ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
             (Econst_int (Int.repr 0) tint) ::
             (Etempvar _fadeTimer tschar) ::
             (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
             (Etempvar _centerTransX tshort) ::
             (Etempvar _centerTransY tshort) ::
             (Eunop Oneg (Etempvar _texTransRadius tshort) tint) ::
             (Eunop Oneg (Etempvar _texTransRadius tshort) tint) ::
             (Econst_int (Int.repr 0) tint) ::
             (Econst_int (Int.repr 63) tint) :: nil))
          (Ssequence
            (Scall None
              (Evar _make_tex_transition_vertex (Tfunction
                                                  ((tptr (Tunion __219 noattr)) ::
                                                   tint :: tschar ::
                                                   (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                   tshort :: tshort ::
                                                   tshort :: tshort ::
                                                   tshort :: tshort :: nil)
                                                  tvoid cc_default))
              ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
               (Econst_int (Int.repr 1) tint) ::
               (Etempvar _fadeTimer tschar) ::
               (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
               (Etempvar _centerTransX tshort) ::
               (Etempvar _centerTransY tshort) ::
               (Etempvar _texTransRadius tshort) ::
               (Eunop Oneg (Etempvar _texTransRadius tshort) tint) ::
               (Econst_int (Int.repr 63) tint) ::
               (Econst_int (Int.repr 63) tint) :: nil))
            (Ssequence
              (Scall None
                (Evar _make_tex_transition_vertex (Tfunction
                                                    ((tptr (Tunion __219 noattr)) ::
                                                     tint :: tschar ::
                                                     (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                     tshort :: tshort ::
                                                     tshort :: tshort ::
                                                     tshort :: tshort :: nil)
                                                    tvoid cc_default))
                ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                 (Econst_int (Int.repr 2) tint) ::
                 (Etempvar _fadeTimer tschar) ::
                 (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                 (Etempvar _centerTransX tshort) ::
                 (Etempvar _centerTransY tshort) ::
                 (Etempvar _texTransRadius tshort) ::
                 (Etempvar _texTransRadius tshort) ::
                 (Econst_int (Int.repr 63) tint) ::
                 (Econst_int (Int.repr 0) tint) :: nil))
              (Ssequence
                (Scall None
                  (Evar _make_tex_transition_vertex (Tfunction
                                                      ((tptr (Tunion __219 noattr)) ::
                                                       tint :: tschar ::
                                                       (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                       tshort :: tshort ::
                                                       tshort :: tshort ::
                                                       tshort :: tshort ::
                                                       nil) tvoid cc_default))
                  ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                   (Econst_int (Int.repr 3) tint) ::
                   (Etempvar _fadeTimer tschar) ::
                   (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                   (Etempvar _centerTransX tshort) ::
                   (Etempvar _centerTransY tshort) ::
                   (Eunop Oneg (Etempvar _texTransRadius tshort) tint) ::
                   (Etempvar _texTransRadius tshort) ::
                   (Econst_int (Int.repr 0) tint) ::
                   (Econst_int (Int.repr 0) tint) :: nil))
                Sbreak))))
        LSnil)))
  (Ssequence
    (Scall None
      (Evar _make_tex_transition_vertex (Tfunction
                                          ((tptr (Tunion __219 noattr)) ::
                                           tint :: tschar ::
                                           (tptr (Tstruct _WarpTransitionData noattr)) ::
                                           tshort :: tshort :: tshort ::
                                           tshort :: tshort :: tshort :: nil)
                                          tvoid cc_default))
      ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
       (Econst_int (Int.repr 4) tint) :: (Etempvar _fadeTimer tschar) ::
       (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
       (Etempvar _centerTransX tshort) :: (Etempvar _centerTransY tshort) ::
       (Eunop Oneg (Econst_int (Int.repr 2000) tint) tint) ::
       (Eunop Oneg (Econst_int (Int.repr 2000) tint) tint) ::
       (Econst_int (Int.repr 0) tint) :: (Econst_int (Int.repr 0) tint) ::
       nil))
    (Ssequence
      (Scall None
        (Evar _make_tex_transition_vertex (Tfunction
                                            ((tptr (Tunion __219 noattr)) ::
                                             tint :: tschar ::
                                             (tptr (Tstruct _WarpTransitionData noattr)) ::
                                             tshort :: tshort :: tshort ::
                                             tshort :: tshort :: tshort ::
                                             nil) tvoid cc_default))
        ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
         (Econst_int (Int.repr 5) tint) :: (Etempvar _fadeTimer tschar) ::
         (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
         (Etempvar _centerTransX tshort) ::
         (Etempvar _centerTransY tshort) ::
         (Econst_int (Int.repr 2000) tint) ::
         (Eunop Oneg (Econst_int (Int.repr 2000) tint) tint) ::
         (Econst_int (Int.repr 0) tint) :: (Econst_int (Int.repr 0) tint) ::
         nil))
      (Ssequence
        (Scall None
          (Evar _make_tex_transition_vertex (Tfunction
                                              ((tptr (Tunion __219 noattr)) ::
                                               tint :: tschar ::
                                               (tptr (Tstruct _WarpTransitionData noattr)) ::
                                               tshort :: tshort :: tshort ::
                                               tshort :: tshort :: tshort ::
                                               nil) tvoid cc_default))
          ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
           (Econst_int (Int.repr 6) tint) :: (Etempvar _fadeTimer tschar) ::
           (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
           (Etempvar _centerTransX tshort) ::
           (Etempvar _centerTransY tshort) ::
           (Econst_int (Int.repr 2000) tint) ::
           (Econst_int (Int.repr 2000) tint) ::
           (Econst_int (Int.repr 0) tint) ::
           (Econst_int (Int.repr 0) tint) :: nil))
        (Scall None
          (Evar _make_tex_transition_vertex (Tfunction
                                              ((tptr (Tunion __219 noattr)) ::
                                               tint :: tschar ::
                                               (tptr (Tstruct _WarpTransitionData noattr)) ::
                                               tshort :: tshort :: tshort ::
                                               tshort :: tshort :: tshort ::
                                               nil) tvoid cc_default))
          ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
           (Econst_int (Int.repr 7) tint) :: (Etempvar _fadeTimer tschar) ::
           (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
           (Etempvar _centerTransX tshort) ::
           (Etempvar _centerTransY tshort) ::
           (Eunop Oneg (Econst_int (Int.repr 2000) tint) tint) ::
           (Econst_int (Int.repr 2000) tint) ::
           (Econst_int (Int.repr 0) tint) ::
           (Econst_int (Int.repr 0) tint) :: nil))))))
|}.

Definition v_sTextureTransitionID := {|
  gvar_info := (tarray (tptr tvoid) 4);
  gvar_init := (Init_addrof _texture_transition_star_half (Ptrofs.repr 0) ::
                Init_addrof _texture_transition_circle_half (Ptrofs.repr 0) ::
                Init_addrof _texture_transition_mario (Ptrofs.repr 0) ::
                Init_addrof _texture_transition_bowser_half (Ptrofs.repr 0) ::
                nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition f_render_textured_transition := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_fadeTimer, tschar) :: (_transTime, tschar) ::
                (_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                (_texID, tschar) :: (_transTexType, tschar) :: nil);
  fn_vars := nil;
  fn_temps := ((_texTransTime, tfloat) :: (_texTransPos, tushort) ::
               (_centerTransX, tshort) :: (_centerTransY, tshort) ::
               (_texTransRadius, tshort) ::
               (_verts, (tptr (Tunion __219 noattr))) ::
               (__g, (tptr (Tunion __305 noattr))) ::
               (__g__1, (tptr (Tunion __305 noattr))) ::
               (__g__2, (tptr (Tunion __305 noattr))) ::
               (__g__3, (tptr (Tunion __305 noattr))) ::
               (__g__4, (tptr (Tunion __305 noattr))) ::
               (__g__5, (tptr (Tunion __305 noattr))) ::
               (__g__6, (tptr (Tunion __305 noattr))) ::
               (__g__7, (tptr (Tunion __305 noattr))) ::
               (__g__8, (tptr (Tunion __305 noattr))) ::
               (__g__9, (tptr (Tunion __305 noattr))) ::
               (__g__10, (tptr (Tunion __305 noattr))) ::
               (__g__11, (tptr (Tunion __305 noattr))) ::
               (__g__12, (tptr (Tunion __305 noattr))) ::
               (__g__13, (tptr (Tunion __305 noattr))) ::
               (__g__14, (tptr (Tunion __305 noattr))) ::
               (__g__15, (tptr (Tunion __305 noattr))) ::
               (__g__16, (tptr (Tunion __305 noattr))) ::
               (__g__17, (tptr (Tunion __305 noattr))) ::
               (__g__18, (tptr (Tunion __305 noattr))) ::
               (__g__19, (tptr (Tunion __305 noattr))) ::
               (__g__20, (tptr (Tunion __305 noattr))) ::
               (__g__21, (tptr (Tunion __305 noattr))) ::
               (__g__22, (tptr (Tunion __305 noattr))) ::
               (__g__23, (tptr (Tunion __305 noattr))) ::
               (__g__24, (tptr (Tunion __305 noattr))) ::
               (__g__25, (tptr (Tunion __305 noattr))) ::
               (__g__26, (tptr (Tunion __305 noattr))) ::
               (__g__27, (tptr (Tunion __305 noattr))) :: (_t'41, tint) ::
               (_t'40, (tptr (Tunion __305 noattr))) ::
               (_t'39, (tptr (Tunion __305 noattr))) ::
               (_t'38, (tptr (Tunion __305 noattr))) ::
               (_t'37, (tptr (Tunion __305 noattr))) ::
               (_t'36, (tptr (Tunion __305 noattr))) ::
               (_t'35, (tptr (Tunion __305 noattr))) ::
               (_t'34, (tptr (Tunion __305 noattr))) ::
               (_t'33, (tptr (Tunion __305 noattr))) :: (_t'32, tint) ::
               (_t'31, tint) :: (_t'30, tint) ::
               (_t'29, (tptr (Tunion __305 noattr))) ::
               (_t'28, (tptr (Tunion __305 noattr))) ::
               (_t'27, (tptr (Tunion __305 noattr))) ::
               (_t'26, (tptr (Tunion __305 noattr))) ::
               (_t'25, (tptr (Tunion __305 noattr))) ::
               (_t'24, (tptr (Tunion __305 noattr))) ::
               (_t'23, (tptr (Tunion __305 noattr))) :: (_t'22, tint) ::
               (_t'21, tint) :: (_t'20, tint) ::
               (_t'19, (tptr (Tunion __305 noattr))) ::
               (_t'18, (tptr (Tunion __305 noattr))) ::
               (_t'17, (tptr (Tunion __305 noattr))) ::
               (_t'16, (tptr (Tunion __305 noattr))) ::
               (_t'15, (tptr (Tunion __305 noattr))) ::
               (_t'14, (tptr (Tunion __305 noattr))) ::
               (_t'13, (tptr (Tunion __305 noattr))) ::
               (_t'12, (tptr (Tunion __305 noattr))) ::
               (_t'11, (tptr (Tunion __305 noattr))) ::
               (_t'10, (tptr (Tunion __305 noattr))) ::
               (_t'9, (tptr (Tunion __305 noattr))) ::
               (_t'8, (tptr (Tunion __305 noattr))) ::
               (_t'7, (tptr (Tunion __305 noattr))) ::
               (_t'6, (tptr tvoid)) :: (_t'5, tshort) :: (_t'4, tshort) ::
               (_t'3, tshort) :: (_t'2, tushort) :: (_t'1, tfloat) ::
               (_t'45, (tptr tvoid)) :: (_t'44, (tptr tvoid)) ::
               (_t'43, tshort) :: (_t'42, tushort) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _calc_tex_transition_time (Tfunction
                                        (tschar :: tschar ::
                                         (tptr (Tstruct _WarpTransitionData noattr)) ::
                                         nil) tfloat cc_default))
      ((Etempvar _fadeTimer tschar) :: (Etempvar _transTime tschar) ::
       (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
       nil))
    (Sset _texTransTime (Etempvar _t'1 tfloat)))
  (Ssequence
    (Ssequence
      (Scall (Some _t'2)
        (Evar _convert_tex_transition_angle_to_pos (Tfunction
                                                     ((tptr (Tstruct _WarpTransitionData noattr)) ::
                                                      nil) tushort
                                                     cc_default))
        ((Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
         nil))
      (Sset _texTransPos (Ecast (Etempvar _t'2 tushort) tushort)))
    (Ssequence
      (Ssequence
        (Scall (Some _t'3)
          (Evar _center_tex_transition_x (Tfunction
                                           ((tptr (Tstruct _WarpTransitionData noattr)) ::
                                            tfloat :: tushort :: nil) tshort
                                           cc_default))
          ((Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
           (Etempvar _texTransTime tfloat) ::
           (Etempvar _texTransPos tushort) :: nil))
        (Sset _centerTransX (Ecast (Etempvar _t'3 tshort) tshort)))
      (Ssequence
        (Ssequence
          (Scall (Some _t'4)
            (Evar _center_tex_transition_y (Tfunction
                                             ((tptr (Tstruct _WarpTransitionData noattr)) ::
                                              tfloat :: tushort :: nil)
                                             tshort cc_default))
            ((Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
             (Etempvar _texTransTime tfloat) ::
             (Etempvar _texTransPos tushort) :: nil))
          (Sset _centerTransY (Ecast (Etempvar _t'4 tshort) tshort)))
        (Ssequence
          (Ssequence
            (Scall (Some _t'5)
              (Evar _calc_tex_transition_radius (Tfunction
                                                  (tschar :: tschar ::
                                                   (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                   nil) tshort cc_default))
              ((Etempvar _fadeTimer tschar) ::
               (Etempvar _transTime tschar) ::
               (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
               nil))
            (Sset _texTransRadius (Ecast (Etempvar _t'5 tshort) tshort)))
          (Ssequence
            (Ssequence
              (Scall (Some _t'6)
                (Evar _alloc_display_list (Tfunction (tuint :: nil)
                                            (tptr tvoid) cc_default))
                ((Ebinop Omul (Econst_int (Int.repr 8) tint)
                   (Esizeof (Tunion __219 noattr) tuint) tuint) :: nil))
              (Sset _verts (Etempvar _t'6 (tptr tvoid))))
            (Ssequence
              (Sifthenelse (Ebinop One
                             (Etempvar _verts (tptr (Tunion __219 noattr)))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Ssequence
                  (Scall None
                    (Evar _load_tex_transition_vertex (Tfunction
                                                        ((tptr (Tunion __219 noattr)) ::
                                                         tschar ::
                                                         (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                         tshort :: tshort ::
                                                         tshort :: tschar ::
                                                         nil) tvoid
                                                        cc_default))
                    ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                     (Etempvar _fadeTimer tschar) ::
                     (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                     (Etempvar _centerTransX tshort) ::
                     (Etempvar _centerTransY tshort) ::
                     (Etempvar _texTransRadius tshort) ::
                     (Etempvar _transTexType tschar) :: nil))
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Sset _t'7
                            (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                          (Sassign
                            (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                            (Ebinop Oadd
                              (Etempvar _t'7 (tptr (Tunion __305 noattr)))
                              (Econst_int (Int.repr 1) tint)
                              (tptr (Tunion __305 noattr)))))
                        (Sset __g
                          (Ecast (Etempvar _t'7 (tptr (Tunion __305 noattr)))
                            (tptr (Tunion __305 noattr)))))
                      (Ssequence
                        (Sassign
                          (Efield
                            (Efield
                              (Ederef
                                (Etempvar __g (tptr (Tunion __305 noattr)))
                                (Tunion __305 noattr)) _words
                              (Tstruct __303 noattr)) _w0 tuint)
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
                                (Etempvar __g (tptr (Tunion __305 noattr)))
                                (Tunion __305 noattr)) _words
                              (Tstruct __303 noattr)) _w1 tuint)
                          (Ecast
                            (Evar _dl_proj_mtx_fullscreen (tarray (Tunion __305 noattr) 0))
                            tuint))))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'8
                              (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                            (Sassign
                              (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                              (Ebinop Oadd
                                (Etempvar _t'8 (tptr (Tunion __305 noattr)))
                                (Econst_int (Int.repr 1) tint)
                                (tptr (Tunion __305 noattr)))))
                          (Sset __g__1
                            (Ecast
                              (Etempvar _t'8 (tptr (Tunion __305 noattr)))
                              (tptr (Tunion __305 noattr)))))
                        (Ssequence
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar __g__1 (tptr (Tunion __305 noattr)))
                                  (Tunion __305 noattr)) _words
                                (Tstruct __303 noattr)) _w0 tuint)
                            (Ebinop Oor
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast (Econst_int (Int.repr 252) tint)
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
                                    (Ecast
                                      (Ebinop Oor
                                        (Ebinop Oor
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ecast
                                                (Ebinop Oshl
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Econst_int (Int.repr 31) tint)
                                                      tuint)
                                                    (Ebinop Osub
                                                      (Ebinop Oshl
                                                        (Econst_int (Int.repr 1) tint)
                                                        (Econst_int (Int.repr 4) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 20) tint)
                                                  tuint) tuint)
                                              (Ecast
                                                (Ebinop Oshl
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Econst_int (Int.repr 31) tint)
                                                      tuint)
                                                    (Ebinop Osub
                                                      (Ebinop Oshl
                                                        (Econst_int (Int.repr 1) tint)
                                                        (Econst_int (Int.repr 5) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 15) tint)
                                                  tuint) tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 7) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 3) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 12) tint)
                                                tuint) tuint) tuint)
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Econst_int (Int.repr 7) tint)
                                                  tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 3) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 9) tint)
                                              tuint) tuint) tuint)
                                        (Ebinop Oor
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Econst_int (Int.repr 31) tint)
                                                  tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 4) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 5) tint)
                                              tuint) tuint)
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Econst_int (Int.repr 31) tint)
                                                  tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 5) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 0) tint)
                                              tuint) tuint) tuint) tuint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 24) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tuint) (Econst_int (Int.repr 0) tint)
                                  tuint) tuint) tuint))
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar __g__1 (tptr (Tunion __305 noattr)))
                                  (Tunion __305 noattr)) _words
                                (Tstruct __303 noattr)) _w1 tuint)
                            (Ecast
                              (Ebinop Oor
                                (Ebinop Oor
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Econst_int (Int.repr 31) tint)
                                              tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 4) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 28) tint)
                                          tuint) tuint)
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Econst_int (Int.repr 4) tint)
                                              tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 3) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 15) tint)
                                          tuint) tuint) tuint)
                                    (Ecast
                                      (Ebinop Oshl
                                        (Ebinop Oand
                                          (Ecast
                                            (Econst_int (Int.repr 7) tint)
                                            tuint)
                                          (Ebinop Osub
                                            (Ebinop Oshl
                                              (Econst_int (Int.repr 1) tint)
                                              (Econst_int (Int.repr 3) tint)
                                              tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint) tuint)
                                        (Econst_int (Int.repr 12) tint)
                                        tuint) tuint) tuint)
                                  (Ecast
                                    (Ebinop Oshl
                                      (Ebinop Oand
                                        (Ecast (Econst_int (Int.repr 4) tint)
                                          tuint)
                                        (Ebinop Osub
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 1) tint)
                                            (Econst_int (Int.repr 3) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 9) tint) tuint)
                                    tuint) tuint)
                                (Ebinop Oor
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Ebinop Oor
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Econst_int (Int.repr 31) tint)
                                                  tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 4) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 24) tint)
                                              tuint) tuint)
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Econst_int (Int.repr 7) tint)
                                                  tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 3) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 21) tint)
                                              tuint) tuint) tuint)
                                        (Ecast
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ecast
                                                (Econst_int (Int.repr 7) tint)
                                                tuint)
                                              (Ebinop Osub
                                                (Ebinop Oshl
                                                  (Econst_int (Int.repr 1) tint)
                                                  (Econst_int (Int.repr 3) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 18) tint)
                                            tuint) tuint) tuint)
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Econst_int (Int.repr 4) tint)
                                              tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 3) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 6) tint)
                                          tuint) tuint) tuint)
                                    (Ecast
                                      (Ebinop Oshl
                                        (Ebinop Oand
                                          (Ecast
                                            (Econst_int (Int.repr 7) tint)
                                            tuint)
                                          (Ebinop Osub
                                            (Ebinop Oshl
                                              (Econst_int (Int.repr 1) tint)
                                              (Econst_int (Int.repr 3) tint)
                                              tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint) tuint)
                                        (Econst_int (Int.repr 3) tint) tuint)
                                      tuint) tuint)
                                  (Ecast
                                    (Ebinop Oshl
                                      (Ebinop Oand
                                        (Ecast (Econst_int (Int.repr 4) tint)
                                          tuint)
                                        (Ebinop Osub
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 1) tint)
                                            (Econst_int (Int.repr 3) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 0) tint) tuint)
                                    tuint) tuint) tuint) tuint))))
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Sset _t'9
                                (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                              (Sassign
                                (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                (Ebinop Oadd
                                  (Etempvar _t'9 (tptr (Tunion __305 noattr)))
                                  (Econst_int (Int.repr 1) tint)
                                  (tptr (Tunion __305 noattr)))))
                            (Sset __g__2
                              (Ecast
                                (Etempvar _t'9 (tptr (Tunion __305 noattr)))
                                (tptr (Tunion __305 noattr)))))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar __g__2 (tptr (Tunion __305 noattr)))
                                    (Tunion __305 noattr)) _words
                                  (Tstruct __303 noattr)) _w0 tuint)
                              (Ebinop Oor
                                (Ebinop Oor
                                  (Ecast
                                    (Ebinop Oshl
                                      (Ebinop Oand
                                        (Ecast
                                          (Econst_int (Int.repr 226) tint)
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
                                        (Ecast
                                          (Ebinop Osub
                                            (Ebinop Osub
                                              (Econst_int (Int.repr 32) tint)
                                              (Econst_int (Int.repr 3) tint)
                                              tint)
                                            (Econst_int (Int.repr 29) tint)
                                            tint) tuint)
                                        (Ebinop Osub
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 1) tint)
                                            (Econst_int (Int.repr 8) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 8) tint) tuint)
                                    tuint) tuint)
                                (Ecast
                                  (Ebinop Oshl
                                    (Ebinop Oand
                                      (Ecast
                                        (Ebinop Osub
                                          (Econst_int (Int.repr 29) tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Ebinop Osub
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 1) tint)
                                          (Econst_int (Int.repr 8) tint)
                                          tint)
                                        (Econst_int (Int.repr 1) tint) tint)
                                      tuint) (Econst_int (Int.repr 0) tint)
                                    tuint) tuint) tuint))
                            (Sassign
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar __g__2 (tptr (Tunion __305 noattr)))
                                    (Tunion __305 noattr)) _words
                                  (Tstruct __303 noattr)) _w1 tuint)
                              (Ecast
                                (Ebinop Oor
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Ebinop Oor
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Econst_int (Int.repr 8) tint)
                                                  (Econst_int (Int.repr 64) tint)
                                                  tint)
                                                (Econst_int (Int.repr 0) tint)
                                                tint)
                                              (Econst_int (Int.repr 0) tint)
                                              tint)
                                            (Econst_int (Int.repr 8192) tint)
                                            tint)
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 0) tint)
                                            (Econst_int (Int.repr 30) tint)
                                            tint) tint)
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 0) tint)
                                          (Econst_int (Int.repr 26) tint)
                                          tint) tint)
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 22) tint) tint)
                                      tint)
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 18) tint) tint)
                                    tint)
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Ebinop Oor
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Econst_int (Int.repr 8) tint)
                                                  (Econst_int (Int.repr 64) tint)
                                                  tint)
                                                (Econst_int (Int.repr 0) tint)
                                                tint)
                                              (Econst_int (Int.repr 0) tint)
                                              tint)
                                            (Econst_int (Int.repr 8192) tint)
                                            tint)
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 0) tint)
                                            (Econst_int (Int.repr 28) tint)
                                            tint) tint)
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 0) tint)
                                          (Econst_int (Int.repr 24) tint)
                                          tint) tint)
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 20) tint) tint)
                                      tint)
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 16) tint) tint)
                                    tint) tint) tuint))))
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Sset _t'10
                                  (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                (Sassign
                                  (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                  (Ebinop Oadd
                                    (Etempvar _t'10 (tptr (Tunion __305 noattr)))
                                    (Econst_int (Int.repr 1) tint)
                                    (tptr (Tunion __305 noattr)))))
                              (Sset __g__3
                                (Ecast
                                  (Etempvar _t'10 (tptr (Tunion __305 noattr)))
                                  (tptr (Tunion __305 noattr)))))
                            (Ssequence
                              (Sassign
                                (Efield
                                  (Efield
                                    (Ederef
                                      (Etempvar __g__3 (tptr (Tunion __305 noattr)))
                                      (Tunion __305 noattr)) _words
                                    (Tstruct __303 noattr)) _w0 tuint)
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
                                            (Econst_int (Int.repr 8) tint)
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
                                            (Econst_int (Int.repr 8) tint)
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
                                      (Etempvar __g__3 (tptr (Tunion __305 noattr)))
                                      (Tunion __305 noattr)) _words
                                    (Tstruct __303 noattr)) _w1 tuint)
                                (Ecast
                                  (Ecast
                                    (Etempvar _verts (tptr (Tunion __219 noattr)))
                                    tuint) tuint))))
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'11
                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                  (Sassign
                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                    (Ebinop Oadd
                                      (Etempvar _t'11 (tptr (Tunion __305 noattr)))
                                      (Econst_int (Int.repr 1) tint)
                                      (tptr (Tunion __305 noattr)))))
                                (Sset __g__4
                                  (Ecast
                                    (Etempvar _t'11 (tptr (Tunion __305 noattr)))
                                    (tptr (Tunion __305 noattr)))))
                              (Ssequence
                                (Sassign
                                  (Efield
                                    (Efield
                                      (Ederef
                                        (Etempvar __g__4 (tptr (Tunion __305 noattr)))
                                        (Tunion __305 noattr)) _words
                                      (Tstruct __303 noattr)) _w0 tuint)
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
                                        (Econst_int (Int.repr 0) tint) tuint)
                                      tuint) tuint))
                                (Sassign
                                  (Efield
                                    (Efield
                                      (Ederef
                                        (Etempvar __g__4 (tptr (Tunion __305 noattr)))
                                        (Tunion __305 noattr)) _words
                                      (Tstruct __303 noattr)) _w1 tuint)
                                  (Ecast
                                    (Evar _dl_transition_draw_filled_region (tarray (Tunion __305 noattr) 0))
                                    tuint))))
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'12
                                      (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                    (Sassign
                                      (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                      (Ebinop Oadd
                                        (Etempvar _t'12 (tptr (Tunion __305 noattr)))
                                        (Econst_int (Int.repr 1) tint)
                                        (tptr (Tunion __305 noattr)))))
                                  (Sset __g__5
                                    (Ecast
                                      (Etempvar _t'12 (tptr (Tunion __305 noattr)))
                                      (tptr (Tunion __305 noattr)))))
                                (Ssequence
                                  (Sassign
                                    (Efield
                                      (Efield
                                        (Ederef
                                          (Etempvar __g__5 (tptr (Tunion __305 noattr)))
                                          (Tunion __305 noattr)) _words
                                        (Tstruct __303 noattr)) _w0 tuint)
                                    (Ecast
                                      (Ebinop Oshl
                                        (Ebinop Oand
                                          (Ecast
                                            (Econst_int (Int.repr 231) tint)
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
                                          (Etempvar __g__5 (tptr (Tunion __305 noattr)))
                                          (Tunion __305 noattr)) _words
                                        (Tstruct __303 noattr)) _w1 tuint)
                                    (Econst_int (Int.repr 0) tint))))
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'13
                                        (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                      (Sassign
                                        (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                        (Ebinop Oadd
                                          (Etempvar _t'13 (tptr (Tunion __305 noattr)))
                                          (Econst_int (Int.repr 1) tint)
                                          (tptr (Tunion __305 noattr)))))
                                    (Sset __g__6
                                      (Ecast
                                        (Etempvar _t'13 (tptr (Tunion __305 noattr)))
                                        (tptr (Tunion __305 noattr)))))
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Efield
                                          (Ederef
                                            (Etempvar __g__6 (tptr (Tunion __305 noattr)))
                                            (Tunion __305 noattr)) _words
                                          (Tstruct __303 noattr)) _w0 tuint)
                                      (Ebinop Oor
                                        (Ecast
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ecast
                                                (Econst_int (Int.repr 252) tint)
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
                                                (Ebinop Oor
                                                  (Ebinop Oor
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
                                                                  (Econst_int (Int.repr 4) tint)
                                                                  tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint) tuint)
                                                            (Econst_int (Int.repr 20) tint)
                                                            tuint) tuint)
                                                        (Ecast
                                                          (Ebinop Oshl
                                                            (Ebinop Oand
                                                              (Ecast
                                                                (Econst_int (Int.repr 4) tint)
                                                                tuint)
                                                              (Ebinop Osub
                                                                (Ebinop Oshl
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (Econst_int (Int.repr 5) tint)
                                                                  tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint) tuint)
                                                            (Econst_int (Int.repr 15) tint)
                                                            tuint) tuint)
                                                        tuint)
                                                      (Ecast
                                                        (Ebinop Oshl
                                                          (Ebinop Oand
                                                            (Ecast
                                                              (Econst_int (Int.repr 7) tint)
                                                              tuint)
                                                            (Ebinop Osub
                                                              (Ebinop Oshl
                                                                (Econst_int (Int.repr 1) tint)
                                                                (Econst_int (Int.repr 3) tint)
                                                                tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint) tuint)
                                                          (Econst_int (Int.repr 12) tint)
                                                          tuint) tuint)
                                                      tuint)
                                                    (Ecast
                                                      (Ebinop Oshl
                                                        (Ebinop Oand
                                                          (Ecast
                                                            (Econst_int (Int.repr 7) tint)
                                                            tuint)
                                                          (Ebinop Osub
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 3) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Econst_int (Int.repr 9) tint)
                                                        tuint) tuint) tuint)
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
                                                              (Econst_int (Int.repr 4) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Econst_int (Int.repr 5) tint)
                                                        tuint) tuint)
                                                    (Ecast
                                                      (Ebinop Oshl
                                                        (Ebinop Oand
                                                          (Ecast
                                                            (Econst_int (Int.repr 4) tint)
                                                            tuint)
                                                          (Ebinop Osub
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 5) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Econst_int (Int.repr 0) tint)
                                                        tuint) tuint) tuint)
                                                  tuint) tuint)
                                              (Ebinop Osub
                                                (Ebinop Oshl
                                                  (Econst_int (Int.repr 1) tint)
                                                  (Econst_int (Int.repr 24) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 0) tint)
                                            tuint) tuint) tuint))
                                    (Sassign
                                      (Efield
                                        (Efield
                                          (Ederef
                                            (Etempvar __g__6 (tptr (Tunion __305 noattr)))
                                            (Tunion __305 noattr)) _words
                                          (Tstruct __303 noattr)) _w1 tuint)
                                      (Ecast
                                        (Ebinop Oor
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ebinop Oor
                                                (Ecast
                                                  (Ebinop Oshl
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Econst_int (Int.repr 31) tint)
                                                        tuint)
                                                      (Ebinop Osub
                                                        (Ebinop Oshl
                                                          (Econst_int (Int.repr 1) tint)
                                                          (Econst_int (Int.repr 4) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 28) tint)
                                                    tuint) tuint)
                                                (Ecast
                                                  (Ebinop Oshl
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Econst_int (Int.repr 31) tint)
                                                        tuint)
                                                      (Ebinop Osub
                                                        (Ebinop Oshl
                                                          (Econst_int (Int.repr 1) tint)
                                                          (Econst_int (Int.repr 3) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 15) tint)
                                                    tuint) tuint) tuint)
                                              (Ecast
                                                (Ebinop Oshl
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Econst_int (Int.repr 7) tint)
                                                      tuint)
                                                    (Ebinop Osub
                                                      (Ebinop Oshl
                                                        (Econst_int (Int.repr 1) tint)
                                                        (Econst_int (Int.repr 3) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 12) tint)
                                                  tuint) tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 1) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 3) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 9) tint)
                                                tuint) tuint) tuint)
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Ebinop Oor
                                                    (Ecast
                                                      (Ebinop Oshl
                                                        (Ebinop Oand
                                                          (Ecast
                                                            (Econst_int (Int.repr 31) tint)
                                                            tuint)
                                                          (Ebinop Osub
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 4) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Econst_int (Int.repr 24) tint)
                                                        tuint) tuint)
                                                    (Ecast
                                                      (Ebinop Oshl
                                                        (Ebinop Oand
                                                          (Ecast
                                                            (Econst_int (Int.repr 7) tint)
                                                            tuint)
                                                          (Ebinop Osub
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 3) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Econst_int (Int.repr 21) tint)
                                                        tuint) tuint) tuint)
                                                  (Ecast
                                                    (Ebinop Oshl
                                                      (Ebinop Oand
                                                        (Ecast
                                                          (Econst_int (Int.repr 7) tint)
                                                          tuint)
                                                        (Ebinop Osub
                                                          (Ebinop Oshl
                                                            (Econst_int (Int.repr 1) tint)
                                                            (Econst_int (Int.repr 3) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint) tuint)
                                                      (Econst_int (Int.repr 18) tint)
                                                      tuint) tuint) tuint)
                                                (Ecast
                                                  (Ebinop Oshl
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Econst_int (Int.repr 31) tint)
                                                        tuint)
                                                      (Ebinop Osub
                                                        (Ebinop Oshl
                                                          (Econst_int (Int.repr 1) tint)
                                                          (Econst_int (Int.repr 3) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 6) tint)
                                                    tuint) tuint) tuint)
                                              (Ecast
                                                (Ebinop Oshl
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Econst_int (Int.repr 7) tint)
                                                      tuint)
                                                    (Ebinop Osub
                                                      (Ebinop Oshl
                                                        (Econst_int (Int.repr 1) tint)
                                                        (Econst_int (Int.repr 3) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 3) tint)
                                                  tuint) tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 1) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 3) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 0) tint)
                                                tuint) tuint) tuint) tuint)
                                        tuint))))
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'14
                                          (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                        (Sassign
                                          (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                          (Ebinop Oadd
                                            (Etempvar _t'14 (tptr (Tunion __305 noattr)))
                                            (Econst_int (Int.repr 1) tint)
                                            (tptr (Tunion __305 noattr)))))
                                      (Sset __g__7
                                        (Ecast
                                          (Etempvar _t'14 (tptr (Tunion __305 noattr)))
                                          (tptr (Tunion __305 noattr)))))
                                    (Ssequence
                                      (Sassign
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar __g__7 (tptr (Tunion __305 noattr)))
                                              (Tunion __305 noattr)) _words
                                            (Tstruct __303 noattr)) _w0
                                          tuint)
                                        (Ebinop Oor
                                          (Ebinop Oor
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 226) tint)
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
                                                    (Ebinop Osub
                                                      (Ebinop Osub
                                                        (Econst_int (Int.repr 32) tint)
                                                        (Econst_int (Int.repr 3) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 29) tint)
                                                      tint) tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 8) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 8) tint)
                                                tuint) tuint) tuint)
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Ebinop Osub
                                                    (Econst_int (Int.repr 29) tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 8) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 0) tint)
                                              tuint) tuint) tuint))
                                      (Sassign
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar __g__7 (tptr (Tunion __305 noattr)))
                                              (Tunion __305 noattr)) _words
                                            (Tstruct __303 noattr)) _w1
                                          tuint)
                                        (Ecast
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Ebinop Oor
                                                    (Ebinop Oor
                                                      (Ebinop Oor
                                                        (Ebinop Oor
                                                          (Ebinop Oor
                                                            (Ebinop Oor
                                                              (Econst_int (Int.repr 8) tint)
                                                              (Econst_int (Int.repr 64) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 256) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 128) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 16384) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 0) tint)
                                                      tint)
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 0) tint)
                                                      (Econst_int (Int.repr 30) tint)
                                                      tint) tint)
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 0) tint)
                                                    (Econst_int (Int.repr 26) tint)
                                                    tint) tint)
                                                (Ebinop Oshl
                                                  (Econst_int (Int.repr 1) tint)
                                                  (Econst_int (Int.repr 22) tint)
                                                  tint) tint)
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 0) tint)
                                                (Econst_int (Int.repr 18) tint)
                                                tint) tint)
                                            (Ebinop Oor
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Ebinop Oor
                                                    (Ebinop Oor
                                                      (Ebinop Oor
                                                        (Ebinop Oor
                                                          (Ebinop Oor
                                                            (Ebinop Oor
                                                              (Econst_int (Int.repr 8) tint)
                                                              (Econst_int (Int.repr 64) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 256) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 128) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 16384) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 0) tint)
                                                      tint)
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 0) tint)
                                                      (Econst_int (Int.repr 28) tint)
                                                      tint) tint)
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 0) tint)
                                                    (Econst_int (Int.repr 24) tint)
                                                    tint) tint)
                                                (Ebinop Oshl
                                                  (Econst_int (Int.repr 1) tint)
                                                  (Econst_int (Int.repr 20) tint)
                                                  tint) tint)
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 0) tint)
                                                (Econst_int (Int.repr 16) tint)
                                                tint) tint) tint) tuint))))
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'15
                                            (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                          (Sassign
                                            (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                            (Ebinop Oadd
                                              (Etempvar _t'15 (tptr (Tunion __305 noattr)))
                                              (Econst_int (Int.repr 1) tint)
                                              (tptr (Tunion __305 noattr)))))
                                        (Sset __g__8
                                          (Ecast
                                            (Etempvar _t'15 (tptr (Tunion __305 noattr)))
                                            (tptr (Tunion __305 noattr)))))
                                      (Ssequence
                                        (Sassign
                                          (Efield
                                            (Efield
                                              (Ederef
                                                (Etempvar __g__8 (tptr (Tunion __305 noattr)))
                                                (Tunion __305 noattr)) _words
                                              (Tstruct __303 noattr)) _w0
                                            tuint)
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ecast
                                                (Ebinop Oshl
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Econst_int (Int.repr 227) tint)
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
                                                      (Ebinop Osub
                                                        (Ebinop Osub
                                                          (Econst_int (Int.repr 32) tint)
                                                          (Econst_int (Int.repr 12) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 2) tint)
                                                        tint) tuint)
                                                    (Ebinop Osub
                                                      (Ebinop Oshl
                                                        (Econst_int (Int.repr 1) tint)
                                                        (Econst_int (Int.repr 8) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 8) tint)
                                                  tuint) tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Ebinop Osub
                                                      (Econst_int (Int.repr 2) tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 8) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 0) tint)
                                                tuint) tuint) tuint))
                                        (Sassign
                                          (Efield
                                            (Efield
                                              (Ederef
                                                (Etempvar __g__8 (tptr (Tunion __305 noattr)))
                                                (Tunion __305 noattr)) _words
                                              (Tstruct __303 noattr)) _w1
                                            tuint)
                                          (Ecast
                                            (Ebinop Oshl
                                              (Econst_int (Int.repr 2) tint)
                                              (Econst_int (Int.repr 12) tint)
                                              tint) tuint))))
                                    (Ssequence
                                      (Sswitch (Etempvar _transTexType tschar)
                                        (LScons (Some 0)
                                          (Ssequence
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'16
                                                  (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                (Sassign
                                                  (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                  (Ebinop Oadd
                                                    (Etempvar _t'16 (tptr (Tunion __305 noattr)))
                                                    (Econst_int (Int.repr 1) tint)
                                                    (tptr (Tunion __305 noattr)))))
                                              (Sset __g__9
                                                (Ecast
                                                  (Etempvar _t'16 (tptr (Tunion __305 noattr)))
                                                  (tptr (Tunion __305 noattr)))))
                                            (Ssequence
                                              (Sassign
                                                (Efield
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar __g__9 (tptr (Tunion __305 noattr)))
                                                      (Tunion __305 noattr))
                                                    _words
                                                    (Tstruct __303 noattr))
                                                  _w0 tuint)
                                                (Ebinop Oor
                                                  (Ebinop Oor
                                                    (Ebinop Oor
                                                      (Ecast
                                                        (Ebinop Oshl
                                                          (Ebinop Oand
                                                            (Ecast
                                                              (Econst_int (Int.repr 253) tint)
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
                                                              (Econst_int (Int.repr 3) tint)
                                                              tuint)
                                                            (Ebinop Osub
                                                              (Ebinop Oshl
                                                                (Econst_int (Int.repr 1) tint)
                                                                (Econst_int (Int.repr 3) tint)
                                                                tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint) tuint)
                                                          (Econst_int (Int.repr 21) tint)
                                                          tuint) tuint)
                                                      tuint)
                                                    (Ecast
                                                      (Ebinop Oshl
                                                        (Ebinop Oand
                                                          (Ecast
                                                            (Econst_int (Int.repr 2) tint)
                                                            tuint)
                                                          (Ebinop Osub
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 2) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Econst_int (Int.repr 19) tint)
                                                        tuint) tuint) tuint)
                                                  (Ecast
                                                    (Ebinop Oshl
                                                      (Ebinop Oand
                                                        (Ecast
                                                          (Ebinop Osub
                                                            (Econst_int (Int.repr 1) tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Ebinop Osub
                                                          (Ebinop Oshl
                                                            (Econst_int (Int.repr 1) tint)
                                                            (Econst_int (Int.repr 12) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint) tuint)
                                                      (Econst_int (Int.repr 0) tint)
                                                      tuint) tuint) tuint))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'45
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Evar _sTextureTransitionID (tarray (tptr tvoid) 4))
                                                        (Etempvar _texID tschar)
                                                        (tptr (tptr tvoid)))
                                                      (tptr tvoid)))
                                                  (Sassign
                                                    (Efield
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar __g__9 (tptr (Tunion __305 noattr)))
                                                          (Tunion __305 noattr))
                                                        _words
                                                        (Tstruct __303 noattr))
                                                      _w1 tuint)
                                                    (Ecast
                                                      (Etempvar _t'45 (tptr tvoid))
                                                      tuint)))
                                                (Ssequence
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'17
                                                        (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                      (Sassign
                                                        (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                        (Ebinop Oadd
                                                          (Etempvar _t'17 (tptr (Tunion __305 noattr)))
                                                          (Econst_int (Int.repr 1) tint)
                                                          (tptr (Tunion __305 noattr)))))
                                                    (Sset __g__10
                                                      (Ecast
                                                        (Etempvar _t'17 (tptr (Tunion __305 noattr)))
                                                        (tptr (Tunion __305 noattr)))))
                                                  (Ssequence
                                                    (Sassign
                                                      (Efield
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar __g__10 (tptr (Tunion __305 noattr)))
                                                            (Tunion __305 noattr))
                                                          _words
                                                          (Tstruct __303 noattr))
                                                        _w0 tuint)
                                                      (Ebinop Oor
                                                        (Ebinop Oor
                                                          (Ebinop Oor
                                                            (Ebinop Oor
                                                              (Ecast
                                                                (Ebinop Oshl
                                                                  (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 245) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                  (Econst_int (Int.repr 24) tint)
                                                                  tuint)
                                                                tuint)
                                                              (Ecast
                                                                (Ebinop Oshl
                                                                  (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                  (Econst_int (Int.repr 21) tint)
                                                                  tuint)
                                                                tuint) tuint)
                                                            (Ecast
                                                              (Ebinop Oshl
                                                                (Ebinop Oand
                                                                  (Ecast
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                  (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  tuint)
                                                                (Econst_int (Int.repr 19) tint)
                                                                tuint) tuint)
                                                            tuint)
                                                          (Ecast
                                                            (Ebinop Oshl
                                                              (Ebinop Oand
                                                                (Ecast
                                                                  (Econst_int (Int.repr 0) tint)
                                                                  tuint)
                                                                (Ebinop Osub
                                                                  (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint)
                                                                tuint)
                                                              (Econst_int (Int.repr 9) tint)
                                                              tuint) tuint)
                                                          tuint)
                                                        (Ecast
                                                          (Ebinop Oshl
                                                            (Ebinop Oand
                                                              (Ecast
                                                                (Econst_int (Int.repr 0) tint)
                                                                tuint)
                                                              (Ebinop Osub
                                                                (Ebinop Oshl
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (Econst_int (Int.repr 9) tint)
                                                                  tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint) tuint)
                                                            (Econst_int (Int.repr 0) tint)
                                                            tuint) tuint)
                                                        tuint))
                                                    (Ssequence
                                                      (Sassign
                                                        (Efield
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar __g__10 (tptr (Tunion __305 noattr)))
                                                              (Tunion __305 noattr))
                                                            _words
                                                            (Tstruct __303 noattr))
                                                          _w1 tuint)
                                                        (Ebinop Oor
                                                          (Ebinop Oor
                                                            (Ebinop Oor
                                                              (Ebinop Oor
                                                                (Ebinop Oor
                                                                  (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 20) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Oor
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 18) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                  (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 6) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 14) tint)
                                                                    tuint)
                                                                    tuint)
                                                                  tuint)
                                                                (Ecast
                                                                  (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tuint)
                                                                  tuint)
                                                                tuint)
                                                              (Ecast
                                                                (Ebinop Oshl
                                                                  (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Oor
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                  (Econst_int (Int.repr 8) tint)
                                                                  tuint)
                                                                tuint) tuint)
                                                            (Ecast
                                                              (Ebinop Oshl
                                                                (Ebinop Oand
                                                                  (Ecast
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tuint)
                                                                  (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  tuint)
                                                                (Econst_int (Int.repr 4) tint)
                                                                tuint) tuint)
                                                            tuint)
                                                          (Ecast
                                                            (Ebinop Oshl
                                                              (Ebinop Oand
                                                                (Ecast
                                                                  (Econst_int (Int.repr 0) tint)
                                                                  tuint)
                                                                (Ebinop Osub
                                                                  (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint)
                                                                tuint)
                                                              (Econst_int (Int.repr 0) tint)
                                                              tuint) tuint)
                                                          tuint))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'18
                                                              (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                            (Sassign
                                                              (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                              (Ebinop Oadd
                                                                (Etempvar _t'18 (tptr (Tunion __305 noattr)))
                                                                (Econst_int (Int.repr 1) tint)
                                                                (tptr (Tunion __305 noattr)))))
                                                          (Sset __g__11
                                                            (Ecast
                                                              (Etempvar _t'18 (tptr (Tunion __305 noattr)))
                                                              (tptr (Tunion __305 noattr)))))
                                                        (Ssequence
                                                          (Sassign
                                                            (Efield
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar __g__11 (tptr (Tunion __305 noattr)))
                                                                  (Tunion __305 noattr))
                                                                _words
                                                                (Tstruct __303 noattr))
                                                              _w0 tuint)
                                                            (Ecast
                                                              (Ebinop Oshl
                                                                (Ebinop Oand
                                                                  (Ecast
                                                                    (Econst_int (Int.repr 230) tint)
                                                                    tuint)
                                                                  (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  tuint)
                                                                (Econst_int (Int.repr 24) tint)
                                                                tuint) tuint))
                                                          (Ssequence
                                                            (Sassign
                                                              (Efield
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar __g__11 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                  _words
                                                                  (Tstruct __303 noattr))
                                                                _w1 tuint)
                                                              (Econst_int (Int.repr 0) tint))
                                                            (Ssequence
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'19
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                                  (Sassign
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'19 (tptr (Tunion __305 noattr)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __305 noattr)))))
                                                                (Sset __g__12
                                                                  (Ecast
                                                                    (Etempvar _t'19 (tptr (Tunion __305 noattr)))
                                                                    (tptr (Tunion __305 noattr)))))
                                                              (Ssequence
                                                                (Sassign
                                                                  (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__12 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w0
                                                                    tuint)
                                                                  (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 243) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint))
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshr
                                                                    (Ebinop Oadd
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 2047) tint)
                                                                    tint)
                                                                    (Sset _t'20
                                                                    (Ecast
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshr
                                                                    (Ebinop Oadd
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint))
                                                                    (Sset _t'20
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 2047) tint)
                                                                    tint)))
                                                                    (Sifthenelse 
                                                                    (Ebinop Ogt
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Ebinop Odiv
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'21
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Sset _t'21
                                                                    (Ecast
                                                                    (Ebinop Odiv
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    tint))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Ogt
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Ebinop Odiv
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'22
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Sset _t'22
                                                                    (Ecast
                                                                    (Ebinop Odiv
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    tint))))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__12 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w1
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Etempvar _t'20 tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Odiv
                                                                    (Ebinop Osub
                                                                    (Ebinop Oadd
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 11) tint)
                                                                    tint)
                                                                    (Etempvar _t'21 tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Etempvar _t'22 tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)))
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'23
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                                    (Sassign
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'23 (tptr (Tunion __305 noattr)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Sset __g__13
                                                                    (Ecast
                                                                    (Etempvar _t'23 (tptr (Tunion __305 noattr)))
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__13 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w0
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 231) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__13 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w1
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'24
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                                    (Sassign
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'24 (tptr (Tunion __305 noattr)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Sset __g__14
                                                                    (Ecast
                                                                    (Etempvar _t'24 (tptr (Tunion __305 noattr)))
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__14 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w0
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 245) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 21) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 19) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Oshr
                                                                    (Ebinop Oadd
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__14 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w1
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 20) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Oor
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 18) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 6) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 14) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Oor
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'25
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                                    (Sassign
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'25 (tptr (Tunion __305 noattr)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Sset __g__15
                                                                    (Ecast
                                                                    (Etempvar _t'25 (tptr (Tunion __305 noattr)))
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__15 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w0
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 242) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__15 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w1
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Osub
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Osub
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint))
                                                                    Sbreak)))))))))))))))))))))
                                          (LScons (Some 1)
                                            (Ssequence
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'26
                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                  (Sassign
                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                    (Ebinop Oadd
                                                      (Etempvar _t'26 (tptr (Tunion __305 noattr)))
                                                      (Econst_int (Int.repr 1) tint)
                                                      (tptr (Tunion __305 noattr)))))
                                                (Sset __g__16
                                                  (Ecast
                                                    (Etempvar _t'26 (tptr (Tunion __305 noattr)))
                                                    (tptr (Tunion __305 noattr)))))
                                              (Ssequence
                                                (Sassign
                                                  (Efield
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar __g__16 (tptr (Tunion __305 noattr)))
                                                        (Tunion __305 noattr))
                                                      _words
                                                      (Tstruct __303 noattr))
                                                    _w0 tuint)
                                                  (Ebinop Oor
                                                    (Ebinop Oor
                                                      (Ebinop Oor
                                                        (Ecast
                                                          (Ebinop Oshl
                                                            (Ebinop Oand
                                                              (Ecast
                                                                (Econst_int (Int.repr 253) tint)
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
                                                                (Econst_int (Int.repr 3) tint)
                                                                tuint)
                                                              (Ebinop Osub
                                                                (Ebinop Oshl
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (Econst_int (Int.repr 3) tint)
                                                                  tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint) tuint)
                                                            (Econst_int (Int.repr 21) tint)
                                                            tuint) tuint)
                                                        tuint)
                                                      (Ecast
                                                        (Ebinop Oshl
                                                          (Ebinop Oand
                                                            (Ecast
                                                              (Econst_int (Int.repr 2) tint)
                                                              tuint)
                                                            (Ebinop Osub
                                                              (Ebinop Oshl
                                                                (Econst_int (Int.repr 1) tint)
                                                                (Econst_int (Int.repr 2) tint)
                                                                tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint) tuint)
                                                          (Econst_int (Int.repr 19) tint)
                                                          tuint) tuint)
                                                      tuint)
                                                    (Ecast
                                                      (Ebinop Oshl
                                                        (Ebinop Oand
                                                          (Ecast
                                                            (Ebinop Osub
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint) tuint)
                                                          (Ebinop Osub
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 12) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Econst_int (Int.repr 0) tint)
                                                        tuint) tuint) tuint))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'44
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _sTextureTransitionID (tarray (tptr tvoid) 4))
                                                          (Etempvar _texID tschar)
                                                          (tptr (tptr tvoid)))
                                                        (tptr tvoid)))
                                                    (Sassign
                                                      (Efield
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar __g__16 (tptr (Tunion __305 noattr)))
                                                            (Tunion __305 noattr))
                                                          _words
                                                          (Tstruct __303 noattr))
                                                        _w1 tuint)
                                                      (Ecast
                                                        (Etempvar _t'44 (tptr tvoid))
                                                        tuint)))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'27
                                                          (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                        (Sassign
                                                          (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                          (Ebinop Oadd
                                                            (Etempvar _t'27 (tptr (Tunion __305 noattr)))
                                                            (Econst_int (Int.repr 1) tint)
                                                            (tptr (Tunion __305 noattr)))))
                                                      (Sset __g__17
                                                        (Ecast
                                                          (Etempvar _t'27 (tptr (Tunion __305 noattr)))
                                                          (tptr (Tunion __305 noattr)))))
                                                    (Ssequence
                                                      (Sassign
                                                        (Efield
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar __g__17 (tptr (Tunion __305 noattr)))
                                                              (Tunion __305 noattr))
                                                            _words
                                                            (Tstruct __303 noattr))
                                                          _w0 tuint)
                                                        (Ebinop Oor
                                                          (Ebinop Oor
                                                            (Ebinop Oor
                                                              (Ebinop Oor
                                                                (Ecast
                                                                  (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 245) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                  tuint)
                                                                (Ecast
                                                                  (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 21) tint)
                                                                    tuint)
                                                                  tuint)
                                                                tuint)
                                                              (Ecast
                                                                (Ebinop Oshl
                                                                  (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                  (Econst_int (Int.repr 19) tint)
                                                                  tuint)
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
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  tuint)
                                                                (Econst_int (Int.repr 9) tint)
                                                                tuint) tuint)
                                                            tuint)
                                                          (Ecast
                                                            (Ebinop Oshl
                                                              (Ebinop Oand
                                                                (Ecast
                                                                  (Econst_int (Int.repr 0) tint)
                                                                  tuint)
                                                                (Ebinop Osub
                                                                  (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint)
                                                                tuint)
                                                              (Econst_int (Int.repr 0) tint)
                                                              tuint) tuint)
                                                          tuint))
                                                      (Ssequence
                                                        (Sassign
                                                          (Efield
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar __g__17 (tptr (Tunion __305 noattr)))
                                                                (Tunion __305 noattr))
                                                              _words
                                                              (Tstruct __303 noattr))
                                                            _w1 tuint)
                                                          (Ebinop Oor
                                                            (Ebinop Oor
                                                              (Ebinop Oor
                                                                (Ebinop Oor
                                                                  (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 20) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 18) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 6) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 14) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                  (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tuint)
                                                                    tuint)
                                                                  tuint)
                                                                (Ecast
                                                                  (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint)
                                                                  tuint)
                                                                tuint)
                                                              (Ecast
                                                                (Ebinop Oshl
                                                                  (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 6) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                  (Econst_int (Int.repr 4) tint)
                                                                  tuint)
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
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  tuint)
                                                                (Econst_int (Int.repr 0) tint)
                                                                tuint) tuint)
                                                            tuint))
                                                        (Ssequence
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'28
                                                                (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                              (Sassign
                                                                (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                                (Ebinop Oadd
                                                                  (Etempvar _t'28 (tptr (Tunion __305 noattr)))
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (tptr (Tunion __305 noattr)))))
                                                            (Sset __g__18
                                                              (Ecast
                                                                (Etempvar _t'28 (tptr (Tunion __305 noattr)))
                                                                (tptr (Tunion __305 noattr)))))
                                                          (Ssequence
                                                            (Sassign
                                                              (Efield
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar __g__18 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                  _words
                                                                  (Tstruct __303 noattr))
                                                                _w0 tuint)
                                                              (Ecast
                                                                (Ebinop Oshl
                                                                  (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 230) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                  (Econst_int (Int.repr 24) tint)
                                                                  tuint)
                                                                tuint))
                                                            (Ssequence
                                                              (Sassign
                                                                (Efield
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__18 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                  _w1 tuint)
                                                                (Econst_int (Int.repr 0) tint))
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'29
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                                    (Sassign
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'29 (tptr (Tunion __305 noattr)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __305 noattr)))))
                                                                  (Sset __g__19
                                                                    (Ecast
                                                                    (Etempvar _t'29 (tptr (Tunion __305 noattr)))
                                                                    (tptr (Tunion __305 noattr)))))
                                                                (Ssequence
                                                                  (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__19 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w0
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 243) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint))
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshr
                                                                    (Ebinop Oadd
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 2047) tint)
                                                                    tint)
                                                                    (Sset _t'30
                                                                    (Ecast
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshr
                                                                    (Ebinop Oadd
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint))
                                                                    (Sset _t'30
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 2047) tint)
                                                                    tint)))
                                                                    (Sifthenelse 
                                                                    (Ebinop Ogt
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Ebinop Odiv
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'31
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Sset _t'31
                                                                    (Ecast
                                                                    (Ebinop Odiv
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    tint))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Ogt
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Ebinop Odiv
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'32
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Sset _t'32
                                                                    (Ecast
                                                                    (Ebinop Odiv
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    tint))))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__19 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w1
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Etempvar _t'30 tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Odiv
                                                                    (Ebinop Osub
                                                                    (Ebinop Oadd
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 11) tint)
                                                                    tint)
                                                                    (Etempvar _t'31 tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Etempvar _t'32 tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'33
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                                    (Sassign
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'33 (tptr (Tunion __305 noattr)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Sset __g__20
                                                                    (Ecast
                                                                    (Etempvar _t'33 (tptr (Tunion __305 noattr)))
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__20 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w0
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 231) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__20 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w1
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'34
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                                    (Sassign
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'34 (tptr (Tunion __305 noattr)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Sset __g__21
                                                                    (Ecast
                                                                    (Etempvar _t'34 (tptr (Tunion __305 noattr)))
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__21 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w0
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 245) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 21) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 19) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Oshr
                                                                    (Ebinop Oadd
                                                                    (Ebinop Omul
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__21 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w1
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 20) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 18) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 6) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 14) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 6) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'35
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                                    (Sassign
                                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'35 (tptr (Tunion __305 noattr)))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Sset __g__22
                                                                    (Ecast
                                                                    (Etempvar _t'35 (tptr (Tunion __305 noattr)))
                                                                    (tptr (Tunion __305 noattr)))))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__22 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w0
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 242) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar __g__22 (tptr (Tunion __305 noattr)))
                                                                    (Tunion __305 noattr))
                                                                    _words
                                                                    (Tstruct __303 noattr))
                                                                    _w1
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 24) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Osub
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ecast
                                                                    (Ebinop Oshl
                                                                    (Ebinop Osub
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tuint))
                                                                    Sbreak)))))))))))))))))))))
                                            LSnil)))
                                      (Ssequence
                                        (Ssequence
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'36
                                                (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                              (Sassign
                                                (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                (Ebinop Oadd
                                                  (Etempvar _t'36 (tptr (Tunion __305 noattr)))
                                                  (Econst_int (Int.repr 1) tint)
                                                  (tptr (Tunion __305 noattr)))))
                                            (Sset __g__23
                                              (Ecast
                                                (Etempvar _t'36 (tptr (Tunion __305 noattr)))
                                                (tptr (Tunion __305 noattr)))))
                                          (Ssequence
                                            (Sassign
                                              (Efield
                                                (Efield
                                                  (Ederef
                                                    (Etempvar __g__23 (tptr (Tunion __305 noattr)))
                                                    (Tunion __305 noattr))
                                                  _words
                                                  (Tstruct __303 noattr)) _w0
                                                tuint)
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Ebinop Oor
                                                    (Ebinop Oor
                                                      (Ecast
                                                        (Ebinop Oshl
                                                          (Ebinop Oand
                                                            (Ecast
                                                              (Econst_int (Int.repr 215) tint)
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
                                                          tuint) tuint)
                                                      tuint)
                                                    (Ecast
                                                      (Ebinop Oshl
                                                        (Ebinop Oand
                                                          (Ecast
                                                            (Econst_int (Int.repr 0) tint)
                                                            tuint)
                                                          (Ebinop Osub
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 3) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Econst_int (Int.repr 11) tint)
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
                                                            (Econst_int (Int.repr 3) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint) tuint)
                                                      (Econst_int (Int.repr 8) tint)
                                                      tuint) tuint) tuint)
                                                (Ecast
                                                  (Ebinop Oshl
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Econst_int (Int.repr 1) tint)
                                                        tuint)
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
                                                    (Etempvar __g__23 (tptr (Tunion __305 noattr)))
                                                    (Tunion __305 noattr))
                                                  _words
                                                  (Tstruct __303 noattr)) _w1
                                                tuint)
                                              (Ebinop Oor
                                                (Ecast
                                                  (Ebinop Oshl
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Econst_int (Int.repr 65535) tint)
                                                        tuint)
                                                      (Ebinop Osub
                                                        (Ebinop Oshl
                                                          (Econst_int (Int.repr 1) tint)
                                                          (Econst_int (Int.repr 16) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 16) tint)
                                                    tuint) tuint)
                                                (Ecast
                                                  (Ebinop Oshl
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Econst_int (Int.repr 65535) tint)
                                                        tuint)
                                                      (Ebinop Osub
                                                        (Ebinop Oshl
                                                          (Econst_int (Int.repr 1) tint)
                                                          (Econst_int (Int.repr 16) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 0) tint)
                                                    tuint) tuint) tuint))))
                                        (Ssequence
                                          (Ssequence
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'37
                                                  (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                (Sassign
                                                  (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                  (Ebinop Oadd
                                                    (Etempvar _t'37 (tptr (Tunion __305 noattr)))
                                                    (Econst_int (Int.repr 1) tint)
                                                    (tptr (Tunion __305 noattr)))))
                                              (Sset __g__24
                                                (Ecast
                                                  (Etempvar _t'37 (tptr (Tunion __305 noattr)))
                                                  (tptr (Tunion __305 noattr)))))
                                            (Ssequence
                                              (Sassign
                                                (Efield
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar __g__24 (tptr (Tunion __305 noattr)))
                                                      (Tunion __305 noattr))
                                                    _words
                                                    (Tstruct __303 noattr))
                                                  _w0 tuint)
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
                                                            (Econst_int (Int.repr 4) tint)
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
                                                            (Econst_int (Int.repr 4) tint)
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
                                                      (Etempvar __g__24 (tptr (Tunion __305 noattr)))
                                                      (Tunion __305 noattr))
                                                    _words
                                                    (Tstruct __303 noattr))
                                                  _w1 tuint)
                                                (Ecast
                                                  (Ecast
                                                    (Etempvar _verts (tptr (Tunion __219 noattr)))
                                                    tuint) tuint))))
                                          (Ssequence
                                            (Ssequence
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'38
                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                  (Sassign
                                                    (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                    (Ebinop Oadd
                                                      (Etempvar _t'38 (tptr (Tunion __305 noattr)))
                                                      (Econst_int (Int.repr 1) tint)
                                                      (tptr (Tunion __305 noattr)))))
                                                (Sset __g__25
                                                  (Ecast
                                                    (Etempvar _t'38 (tptr (Tunion __305 noattr)))
                                                    (tptr (Tunion __305 noattr)))))
                                              (Ssequence
                                                (Sassign
                                                  (Efield
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar __g__25 (tptr (Tunion __305 noattr)))
                                                        (Tunion __305 noattr))
                                                      _words
                                                      (Tstruct __303 noattr))
                                                    _w0 tuint)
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
                                                          tuint) tuint)
                                                      tuint)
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
                                                        (Etempvar __g__25 (tptr (Tunion __305 noattr)))
                                                        (Tunion __305 noattr))
                                                      _words
                                                      (Tstruct __303 noattr))
                                                    _w1 tuint)
                                                  (Ecast
                                                    (Evar _dl_draw_quad_verts_0123 (tarray (Tunion __305 noattr) 0))
                                                    tuint))))
                                            (Ssequence
                                              (Ssequence
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'39
                                                      (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                    (Sassign
                                                      (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                      (Ebinop Oadd
                                                        (Etempvar _t'39 (tptr (Tunion __305 noattr)))
                                                        (Econst_int (Int.repr 1) tint)
                                                        (tptr (Tunion __305 noattr)))))
                                                  (Sset __g__26
                                                    (Ecast
                                                      (Etempvar _t'39 (tptr (Tunion __305 noattr)))
                                                      (tptr (Tunion __305 noattr)))))
                                                (Ssequence
                                                  (Sassign
                                                    (Efield
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar __g__26 (tptr (Tunion __305 noattr)))
                                                          (Tunion __305 noattr))
                                                        _words
                                                        (Tstruct __303 noattr))
                                                      _w0 tuint)
                                                    (Ebinop Oor
                                                      (Ebinop Oor
                                                        (Ebinop Oor
                                                          (Ebinop Oor
                                                            (Ecast
                                                              (Ebinop Oshl
                                                                (Ebinop Oand
                                                                  (Ecast
                                                                    (Econst_int (Int.repr 215) tint)
                                                                    tuint)
                                                                  (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  tuint)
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
                                                                    tint)
                                                                  tuint)
                                                                (Econst_int (Int.repr 16) tint)
                                                                tuint) tuint)
                                                            tuint)
                                                          (Ecast
                                                            (Ebinop Oshl
                                                              (Ebinop Oand
                                                                (Ecast
                                                                  (Econst_int (Int.repr 0) tint)
                                                                  tuint)
                                                                (Ebinop Osub
                                                                  (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint)
                                                                tuint)
                                                              (Econst_int (Int.repr 11) tint)
                                                              tuint) tuint)
                                                          tuint)
                                                        (Ecast
                                                          (Ebinop Oshl
                                                            (Ebinop Oand
                                                              (Ecast
                                                                (Econst_int (Int.repr 0) tint)
                                                                tuint)
                                                              (Ebinop Osub
                                                                (Ebinop Oshl
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (Econst_int (Int.repr 3) tint)
                                                                  tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint) tuint)
                                                            (Econst_int (Int.repr 8) tint)
                                                            tuint) tuint)
                                                        tuint)
                                                      (Ecast
                                                        (Ebinop Oshl
                                                          (Ebinop Oand
                                                            (Ecast
                                                              (Econst_int (Int.repr 0) tint)
                                                              tuint)
                                                            (Ebinop Osub
                                                              (Ebinop Oshl
                                                                (Econst_int (Int.repr 1) tint)
                                                                (Econst_int (Int.repr 7) tint)
                                                                tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint) tuint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tuint) tuint)
                                                      tuint))
                                                  (Sassign
                                                    (Efield
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar __g__26 (tptr (Tunion __305 noattr)))
                                                          (Tunion __305 noattr))
                                                        _words
                                                        (Tstruct __303 noattr))
                                                      _w1 tuint)
                                                    (Ebinop Oor
                                                      (Ecast
                                                        (Ebinop Oshl
                                                          (Ebinop Oand
                                                            (Ecast
                                                              (Econst_int (Int.repr 65535) tint)
                                                              tuint)
                                                            (Ebinop Osub
                                                              (Ebinop Oshl
                                                                (Econst_int (Int.repr 1) tint)
                                                                (Econst_int (Int.repr 16) tint)
                                                                tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint) tuint)
                                                          (Econst_int (Int.repr 16) tint)
                                                          tuint) tuint)
                                                      (Ecast
                                                        (Ebinop Oshl
                                                          (Ebinop Oand
                                                            (Ecast
                                                              (Econst_int (Int.repr 65535) tint)
                                                              tuint)
                                                            (Ebinop Osub
                                                              (Ebinop Oshl
                                                                (Econst_int (Int.repr 1) tint)
                                                                (Econst_int (Int.repr 16) tint)
                                                                tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint) tuint)
                                                          (Econst_int (Int.repr 0) tint)
                                                          tuint) tuint)
                                                      tuint))))
                                              (Ssequence
                                                (Ssequence
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'40
                                                        (Evar _gDisplayListHead (tptr (Tunion __305 noattr))))
                                                      (Sassign
                                                        (Evar _gDisplayListHead (tptr (Tunion __305 noattr)))
                                                        (Ebinop Oadd
                                                          (Etempvar _t'40 (tptr (Tunion __305 noattr)))
                                                          (Econst_int (Int.repr 1) tint)
                                                          (tptr (Tunion __305 noattr)))))
                                                    (Sset __g__27
                                                      (Ecast
                                                        (Etempvar _t'40 (tptr (Tunion __305 noattr)))
                                                        (tptr (Tunion __305 noattr)))))
                                                  (Ssequence
                                                    (Sassign
                                                      (Efield
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar __g__27 (tptr (Tunion __305 noattr)))
                                                            (Tunion __305 noattr))
                                                          _words
                                                          (Tstruct __303 noattr))
                                                        _w0 tuint)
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
                                                                  tint)
                                                                tuint)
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
                                                                  tint)
                                                                tuint)
                                                              (Econst_int (Int.repr 16) tint)
                                                              tuint) tuint)
                                                          tuint)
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
                                                            tuint) tuint)
                                                        tuint))
                                                    (Sassign
                                                      (Efield
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar __g__27 (tptr (Tunion __305 noattr)))
                                                            (Tunion __305 noattr))
                                                          _words
                                                          (Tstruct __303 noattr))
                                                        _w1 tuint)
                                                      (Ecast
                                                        (Evar _dl_screen_transition_end (tarray (Tunion __305 noattr) 0))
                                                        tuint))))
                                                (Ssequence
                                                  (Sset _t'42
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Evar _sTransitionTextureFadeCount (tarray tushort 2))
                                                        (Etempvar _fadeTimer tschar)
                                                        (tptr tushort))
                                                      tushort))
                                                  (Ssequence
                                                    (Sset _t'43
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr)))
                                                          (Tstruct _WarpTransitionData noattr))
                                                        _texTimer tshort))
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _sTransitionTextureFadeCount (tarray tushort 2))
                                                          (Etempvar _fadeTimer tschar)
                                                          (tptr tushort))
                                                        tushort)
                                                      (Ebinop Oadd
                                                        (Etempvar _t'42 tushort)
                                                        (Etempvar _t'43 tshort)
                                                        tint))))))))))))))))))))
                Sskip)
              (Ssequence
                (Scall (Some _t'41)
                  (Evar _set_and_reset_transition_fade_timer (Tfunction
                                                               (tschar ::
                                                                tuchar ::
                                                                nil) tint
                                                               cc_default))
                  ((Etempvar _fadeTimer tschar) ::
                   (Etempvar _transTime tschar) :: nil))
                (Sreturn (Some (Etempvar _t'41 tint)))))))))))
|}.

Definition f_render_screen_transition := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_fadeTimer, tschar) :: (_transType, tschar) ::
                (_transTime, tuchar) ::
                (_transData, (tptr (Tstruct _WarpTransitionData noattr))) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'10, tint) :: (_t'9, tint) :: (_t'8, tint) ::
               (_t'7, tint) :: (_t'6, tint) :: (_t'5, tint) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sswitch (Etempvar _transType tschar)
    (LScons (Some 0)
      (Ssequence
        (Ssequence
          (Scall (Some _t'1)
            (Evar _render_fade_transition_from_color (Tfunction
                                                       (tschar :: tuchar ::
                                                        (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                        nil) tint cc_default))
            ((Etempvar _fadeTimer tschar) :: (Etempvar _transTime tuchar) ::
             (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
             nil))
          (Sreturn (Some (Etempvar _t'1 tint))))
        Sbreak)
      (LScons (Some 1)
        (Ssequence
          (Ssequence
            (Scall (Some _t'2)
              (Evar _render_fade_transition_into_color (Tfunction
                                                         (tschar :: tuchar ::
                                                          (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                          nil) tint
                                                         cc_default))
              ((Etempvar _fadeTimer tschar) ::
               (Etempvar _transTime tuchar) ::
               (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
               nil))
            (Sreturn (Some (Etempvar _t'2 tint))))
          Sbreak)
        (LScons (Some 8)
          (Ssequence
            (Ssequence
              (Scall (Some _t'3)
                (Evar _render_textured_transition (Tfunction
                                                    (tschar :: tschar ::
                                                     (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                     tschar :: tschar :: nil)
                                                    tint cc_default))
                ((Etempvar _fadeTimer tschar) ::
                 (Etempvar _transTime tuchar) ::
                 (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Econst_int (Int.repr 0) tint) :: nil))
              (Sreturn (Some (Etempvar _t'3 tint))))
            Sbreak)
          (LScons (Some 9)
            (Ssequence
              (Ssequence
                (Scall (Some _t'4)
                  (Evar _render_textured_transition (Tfunction
                                                      (tschar :: tschar ::
                                                       (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                       tschar :: tschar ::
                                                       nil) tint cc_default))
                  ((Etempvar _fadeTimer tschar) ::
                   (Etempvar _transTime tuchar) ::
                   (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                   (Econst_int (Int.repr 0) tint) ::
                   (Econst_int (Int.repr 0) tint) :: nil))
                (Sreturn (Some (Etempvar _t'4 tint))))
              Sbreak)
            (LScons (Some 10)
              (Ssequence
                (Ssequence
                  (Scall (Some _t'5)
                    (Evar _render_textured_transition (Tfunction
                                                        (tschar :: tschar ::
                                                         (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                         tschar :: tschar ::
                                                         nil) tint
                                                        cc_default))
                    ((Etempvar _fadeTimer tschar) ::
                     (Etempvar _transTime tuchar) ::
                     (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                     (Econst_int (Int.repr 1) tint) ::
                     (Econst_int (Int.repr 0) tint) :: nil))
                  (Sreturn (Some (Etempvar _t'5 tint))))
                Sbreak)
              (LScons (Some 11)
                (Ssequence
                  (Ssequence
                    (Scall (Some _t'6)
                      (Evar _render_textured_transition (Tfunction
                                                          (tschar ::
                                                           tschar ::
                                                           (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                           tschar ::
                                                           tschar :: nil)
                                                          tint cc_default))
                      ((Etempvar _fadeTimer tschar) ::
                       (Etempvar _transTime tuchar) ::
                       (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                       (Econst_int (Int.repr 1) tint) ::
                       (Econst_int (Int.repr 0) tint) :: nil))
                    (Sreturn (Some (Etempvar _t'6 tint))))
                  Sbreak)
                (LScons (Some 16)
                  (Ssequence
                    (Ssequence
                      (Scall (Some _t'7)
                        (Evar _render_textured_transition (Tfunction
                                                            (tschar ::
                                                             tschar ::
                                                             (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                             tschar ::
                                                             tschar :: nil)
                                                            tint cc_default))
                        ((Etempvar _fadeTimer tschar) ::
                         (Etempvar _transTime tuchar) ::
                         (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                         (Econst_int (Int.repr 2) tint) ::
                         (Econst_int (Int.repr 1) tint) :: nil))
                      (Sreturn (Some (Etempvar _t'7 tint))))
                    Sbreak)
                  (LScons (Some 17)
                    (Ssequence
                      (Ssequence
                        (Scall (Some _t'8)
                          (Evar _render_textured_transition (Tfunction
                                                              (tschar ::
                                                               tschar ::
                                                               (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                               tschar ::
                                                               tschar :: nil)
                                                              tint
                                                              cc_default))
                          ((Etempvar _fadeTimer tschar) ::
                           (Etempvar _transTime tuchar) ::
                           (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                           (Econst_int (Int.repr 2) tint) ::
                           (Econst_int (Int.repr 1) tint) :: nil))
                        (Sreturn (Some (Etempvar _t'8 tint))))
                      Sbreak)
                    (LScons (Some 18)
                      (Ssequence
                        (Ssequence
                          (Scall (Some _t'9)
                            (Evar _render_textured_transition (Tfunction
                                                                (tschar ::
                                                                 tschar ::
                                                                 (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                                 tschar ::
                                                                 tschar ::
                                                                 nil) tint
                                                                cc_default))
                            ((Etempvar _fadeTimer tschar) ::
                             (Etempvar _transTime tuchar) ::
                             (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                             (Econst_int (Int.repr 3) tint) ::
                             (Econst_int (Int.repr 0) tint) :: nil))
                          (Sreturn (Some (Etempvar _t'9 tint))))
                        Sbreak)
                      (LScons (Some 19)
                        (Ssequence
                          (Ssequence
                            (Scall (Some _t'10)
                              (Evar _render_textured_transition (Tfunction
                                                                  (tschar ::
                                                                   tschar ::
                                                                   (tptr (Tstruct _WarpTransitionData noattr)) ::
                                                                   tschar ::
                                                                   tschar ::
                                                                   nil) tint
                                                                  cc_default))
                              ((Etempvar _fadeTimer tschar) ::
                               (Etempvar _transTime tuchar) ::
                               (Etempvar _transData (tptr (Tstruct _WarpTransitionData noattr))) ::
                               (Econst_int (Int.repr 3) tint) ::
                               (Econst_int (Int.repr 0) tint) :: nil))
                            (Sreturn (Some (Etempvar _t'10 tint))))
                          Sbreak)
                        LSnil)))))))))))
  (Sreturn (Some (Econst_int (Int.repr 0) tint))))
|}.

Definition f_render_cannon_circle_base := {|
  fn_return := (tptr (Tunion __305 noattr));
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((_verts, (tptr (Tunion __219 noattr))) ::
               (_dlist, (tptr (Tunion __305 noattr))) ::
               (_g, (tptr (Tunion __305 noattr))) ::
               (__g, (tptr (Tunion __305 noattr))) ::
               (__g__1, (tptr (Tunion __305 noattr))) ::
               (__g__2, (tptr (Tunion __305 noattr))) ::
               (__g__3, (tptr (Tunion __305 noattr))) ::
               (__g__4, (tptr (Tunion __305 noattr))) ::
               (__g__5, (tptr (Tunion __305 noattr))) ::
               (__g__6, (tptr (Tunion __305 noattr))) ::
               (__g__7, (tptr (Tunion __305 noattr))) ::
               (__g__8, (tptr (Tunion __305 noattr))) ::
               (__g__9, (tptr (Tunion __305 noattr))) ::
               (__g__10, (tptr (Tunion __305 noattr))) ::
               (__g__11, (tptr (Tunion __305 noattr))) ::
               (__g__12, (tptr (Tunion __305 noattr))) ::
               (__g__13, (tptr (Tunion __305 noattr))) ::
               (__g__14, (tptr (Tunion __305 noattr))) ::
               (__g__15, (tptr (Tunion __305 noattr))) :: (_t'21, tint) ::
               (_t'20, (tptr (Tunion __305 noattr))) ::
               (_t'19, (tptr (Tunion __305 noattr))) ::
               (_t'18, (tptr (Tunion __305 noattr))) ::
               (_t'17, (tptr (Tunion __305 noattr))) ::
               (_t'16, (tptr (Tunion __305 noattr))) ::
               (_t'15, (tptr (Tunion __305 noattr))) ::
               (_t'14, (tptr (Tunion __305 noattr))) ::
               (_t'13, (tptr (Tunion __305 noattr))) :: (_t'12, tint) ::
               (_t'11, tint) :: (_t'10, tint) ::
               (_t'9, (tptr (Tunion __305 noattr))) ::
               (_t'8, (tptr (Tunion __305 noattr))) ::
               (_t'7, (tptr (Tunion __305 noattr))) ::
               (_t'6, (tptr (Tunion __305 noattr))) ::
               (_t'5, (tptr (Tunion __305 noattr))) ::
               (_t'4, (tptr (Tunion __305 noattr))) ::
               (_t'3, (tptr (Tunion __305 noattr))) ::
               (_t'2, (tptr tvoid)) :: (_t'1, (tptr tvoid)) ::
               (_t'22, (tptr tvoid)) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _alloc_display_list (Tfunction (tuint :: nil) (tptr tvoid)
                                  cc_default))
      ((Ebinop Omul (Econst_int (Int.repr 4) tint)
         (Esizeof (Tunion __219 noattr) tuint) tuint) :: nil))
    (Sset _verts (Etempvar _t'1 (tptr tvoid))))
  (Ssequence
    (Ssequence
      (Scall (Some _t'2)
        (Evar _alloc_display_list (Tfunction (tuint :: nil) (tptr tvoid)
                                    cc_default))
        ((Ebinop Omul (Econst_int (Int.repr 16) tint)
           (Esizeof (Tunion __305 noattr) tuint) tuint) :: nil))
      (Sset _dlist (Etempvar _t'2 (tptr tvoid))))
    (Ssequence
      (Sset _g (Etempvar _dlist (tptr (Tunion __305 noattr))))
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop One
                         (Etempvar _verts (tptr (Tunion __219 noattr)))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sset _t'21
              (Ecast
                (Ebinop One (Etempvar _dlist (tptr (Tunion __305 noattr)))
                  (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                tbool))
            (Sset _t'21 (Econst_int (Int.repr 0) tint)))
          (Sifthenelse (Etempvar _t'21 tint)
            (Ssequence
              (Scall None
                (Evar _make_vertex (Tfunction
                                     ((tptr (Tunion __219 noattr)) :: tint ::
                                      tshort :: tshort :: tshort :: tshort ::
                                      tshort :: tuchar :: tuchar :: tuchar ::
                                      tuchar :: nil) tvoid cc_default))
                ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                 (Eunop Oneg (Econst_int (Int.repr 1152) tint) tint) ::
                 (Econst_int (Int.repr 1824) tint) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Econst_int (Int.repr 255) tint) :: nil))
              (Ssequence
                (Scall None
                  (Evar _make_vertex (Tfunction
                                       ((tptr (Tunion __219 noattr)) ::
                                        tint :: tshort :: tshort :: tshort ::
                                        tshort :: tshort :: tuchar ::
                                        tuchar :: tuchar :: tuchar :: nil)
                                       tvoid cc_default))
                  ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                   (Econst_int (Int.repr 1) tint) ::
                   (Econst_int (Int.repr 320) tint) ::
                   (Econst_int (Int.repr 0) tint) ::
                   (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                   (Econst_int (Int.repr 1152) tint) ::
                   (Econst_int (Int.repr 1824) tint) ::
                   (Econst_int (Int.repr 0) tint) ::
                   (Econst_int (Int.repr 0) tint) ::
                   (Econst_int (Int.repr 0) tint) ::
                   (Econst_int (Int.repr 255) tint) :: nil))
                (Ssequence
                  (Scall None
                    (Evar _make_vertex (Tfunction
                                         ((tptr (Tunion __219 noattr)) ::
                                          tint :: tshort :: tshort ::
                                          tshort :: tshort :: tshort ::
                                          tuchar :: tuchar :: tuchar ::
                                          tuchar :: nil) tvoid cc_default))
                    ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                     (Econst_int (Int.repr 2) tint) ::
                     (Econst_int (Int.repr 320) tint) ::
                     (Econst_int (Int.repr 240) tint) ::
                     (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                     (Econst_int (Int.repr 1152) tint) ::
                     (Econst_int (Int.repr 192) tint) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Econst_int (Int.repr 255) tint) :: nil))
                  (Ssequence
                    (Scall None
                      (Evar _make_vertex (Tfunction
                                           ((tptr (Tunion __219 noattr)) ::
                                            tint :: tshort :: tshort ::
                                            tshort :: tshort :: tshort ::
                                            tuchar :: tuchar :: tuchar ::
                                            tuchar :: nil) tvoid cc_default))
                      ((Etempvar _verts (tptr (Tunion __219 noattr))) ::
                       (Econst_int (Int.repr 3) tint) ::
                       (Econst_int (Int.repr 0) tint) ::
                       (Econst_int (Int.repr 240) tint) ::
                       (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                       (Eunop Oneg (Econst_int (Int.repr 1152) tint) tint) ::
                       (Econst_int (Int.repr 192) tint) ::
                       (Econst_int (Int.repr 0) tint) ::
                       (Econst_int (Int.repr 0) tint) ::
                       (Econst_int (Int.repr 0) tint) ::
                       (Econst_int (Int.repr 255) tint) :: nil))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'3
                              (Etempvar _g (tptr (Tunion __305 noattr))))
                            (Sset _g
                              (Ebinop Oadd
                                (Etempvar _t'3 (tptr (Tunion __305 noattr)))
                                (Econst_int (Int.repr 1) tint)
                                (tptr (Tunion __305 noattr)))))
                          (Sset __g
                            (Ecast
                              (Etempvar _t'3 (tptr (Tunion __305 noattr)))
                              (tptr (Tunion __305 noattr)))))
                        (Ssequence
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar __g (tptr (Tunion __305 noattr)))
                                  (Tunion __305 noattr)) _words
                                (Tstruct __303 noattr)) _w0 tuint)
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
                                          (Econst_int (Int.repr 8) tint)
                                          tint)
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
                                          (Econst_int (Int.repr 8) tint)
                                          tint)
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
                                  (Etempvar __g (tptr (Tunion __305 noattr)))
                                  (Tunion __305 noattr)) _words
                                (Tstruct __303 noattr)) _w1 tuint)
                            (Ecast
                              (Evar _dl_proj_mtx_fullscreen (tarray (Tunion __305 noattr) 0))
                              tuint))))
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Sset _t'4
                                (Etempvar _g (tptr (Tunion __305 noattr))))
                              (Sset _g
                                (Ebinop Oadd
                                  (Etempvar _t'4 (tptr (Tunion __305 noattr)))
                                  (Econst_int (Int.repr 1) tint)
                                  (tptr (Tunion __305 noattr)))))
                            (Sset __g__1
                              (Ecast
                                (Etempvar _t'4 (tptr (Tunion __305 noattr)))
                                (tptr (Tunion __305 noattr)))))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar __g__1 (tptr (Tunion __305 noattr)))
                                    (Tunion __305 noattr)) _words
                                  (Tstruct __303 noattr)) _w0 tuint)
                              (Ebinop Oor
                                (Ecast
                                  (Ebinop Oshl
                                    (Ebinop Oand
                                      (Ecast (Econst_int (Int.repr 252) tint)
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
                                      (Ecast
                                        (Ebinop Oor
                                          (Ebinop Oor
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
                                                          (Econst_int (Int.repr 4) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 20) tint)
                                                    tuint) tuint)
                                                (Ecast
                                                  (Ebinop Oshl
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Econst_int (Int.repr 4) tint)
                                                        tuint)
                                                      (Ebinop Osub
                                                        (Ebinop Oshl
                                                          (Econst_int (Int.repr 1) tint)
                                                          (Econst_int (Int.repr 5) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 15) tint)
                                                    tuint) tuint) tuint)
                                              (Ecast
                                                (Ebinop Oshl
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Econst_int (Int.repr 7) tint)
                                                      tuint)
                                                    (Ebinop Osub
                                                      (Ebinop Oshl
                                                        (Econst_int (Int.repr 1) tint)
                                                        (Econst_int (Int.repr 3) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 12) tint)
                                                  tuint) tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 7) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 3) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 9) tint)
                                                tuint) tuint) tuint)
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
                                                      (Econst_int (Int.repr 4) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 5) tint)
                                                tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 4) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 5) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 0) tint)
                                                tuint) tuint) tuint) tuint)
                                        tuint)
                                      (Ebinop Osub
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 1) tint)
                                          (Econst_int (Int.repr 24) tint)
                                          tint)
                                        (Econst_int (Int.repr 1) tint) tint)
                                      tuint) (Econst_int (Int.repr 0) tint)
                                    tuint) tuint) tuint))
                            (Sassign
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar __g__1 (tptr (Tunion __305 noattr)))
                                    (Tunion __305 noattr)) _words
                                  (Tstruct __303 noattr)) _w1 tuint)
                              (Ecast
                                (Ebinop Oor
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Ecast
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ecast
                                                (Econst_int (Int.repr 31) tint)
                                                tuint)
                                              (Ebinop Osub
                                                (Ebinop Oshl
                                                  (Econst_int (Int.repr 1) tint)
                                                  (Econst_int (Int.repr 4) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 28) tint)
                                            tuint) tuint)
                                        (Ecast
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ecast
                                                (Econst_int (Int.repr 31) tint)
                                                tuint)
                                              (Ebinop Osub
                                                (Ebinop Oshl
                                                  (Econst_int (Int.repr 1) tint)
                                                  (Econst_int (Int.repr 3) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 15) tint)
                                            tuint) tuint) tuint)
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Econst_int (Int.repr 7) tint)
                                              tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 3) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 12) tint)
                                          tuint) tuint) tuint)
                                    (Ecast
                                      (Ebinop Oshl
                                        (Ebinop Oand
                                          (Ecast
                                            (Econst_int (Int.repr 1) tint)
                                            tuint)
                                          (Ebinop Osub
                                            (Ebinop Oshl
                                              (Econst_int (Int.repr 1) tint)
                                              (Econst_int (Int.repr 3) tint)
                                              tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint) tuint)
                                        (Econst_int (Int.repr 9) tint) tuint)
                                      tuint) tuint)
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Ebinop Oor
                                          (Ebinop Oor
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 31) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 4) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 24) tint)
                                                tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 7) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 3) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 21) tint)
                                                tuint) tuint) tuint)
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Econst_int (Int.repr 7) tint)
                                                  tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 3) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 18) tint)
                                              tuint) tuint) tuint)
                                        (Ecast
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ecast
                                                (Econst_int (Int.repr 31) tint)
                                                tuint)
                                              (Ebinop Osub
                                                (Ebinop Oshl
                                                  (Econst_int (Int.repr 1) tint)
                                                  (Econst_int (Int.repr 3) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 6) tint)
                                            tuint) tuint) tuint)
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Econst_int (Int.repr 7) tint)
                                              tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 3) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 3) tint)
                                          tuint) tuint) tuint)
                                    (Ecast
                                      (Ebinop Oshl
                                        (Ebinop Oand
                                          (Ecast
                                            (Econst_int (Int.repr 1) tint)
                                            tuint)
                                          (Ebinop Osub
                                            (Ebinop Oshl
                                              (Econst_int (Int.repr 1) tint)
                                              (Econst_int (Int.repr 3) tint)
                                              tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint) tuint)
                                        (Econst_int (Int.repr 0) tint) tuint)
                                      tuint) tuint) tuint) tuint))))
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Sset _t'5
                                  (Etempvar _g (tptr (Tunion __305 noattr))))
                                (Sset _g
                                  (Ebinop Oadd
                                    (Etempvar _t'5 (tptr (Tunion __305 noattr)))
                                    (Econst_int (Int.repr 1) tint)
                                    (tptr (Tunion __305 noattr)))))
                              (Sset __g__2
                                (Ecast
                                  (Etempvar _t'5 (tptr (Tunion __305 noattr)))
                                  (tptr (Tunion __305 noattr)))))
                            (Ssequence
                              (Sassign
                                (Efield
                                  (Efield
                                    (Ederef
                                      (Etempvar __g__2 (tptr (Tunion __305 noattr)))
                                      (Tunion __305 noattr)) _words
                                    (Tstruct __303 noattr)) _w0 tuint)
                                (Ebinop Oor
                                  (Ebinop Oor
                                    (Ecast
                                      (Ebinop Oshl
                                        (Ebinop Oand
                                          (Ecast
                                            (Econst_int (Int.repr 227) tint)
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
                                            (Ebinop Osub
                                              (Ebinop Osub
                                                (Econst_int (Int.repr 32) tint)
                                                (Econst_int (Int.repr 12) tint)
                                                tint)
                                              (Econst_int (Int.repr 2) tint)
                                              tint) tuint)
                                          (Ebinop Osub
                                            (Ebinop Oshl
                                              (Econst_int (Int.repr 1) tint)
                                              (Econst_int (Int.repr 8) tint)
                                              tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint) tuint)
                                        (Econst_int (Int.repr 8) tint) tuint)
                                      tuint) tuint)
                                  (Ecast
                                    (Ebinop Oshl
                                      (Ebinop Oand
                                        (Ecast
                                          (Ebinop Osub
                                            (Econst_int (Int.repr 2) tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint) tuint)
                                        (Ebinop Osub
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 1) tint)
                                            (Econst_int (Int.repr 8) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 0) tint) tuint)
                                    tuint) tuint))
                              (Sassign
                                (Efield
                                  (Efield
                                    (Ederef
                                      (Etempvar __g__2 (tptr (Tunion __305 noattr)))
                                      (Tunion __305 noattr)) _words
                                    (Tstruct __303 noattr)) _w1 tuint)
                                (Ecast
                                  (Ebinop Oshl (Econst_int (Int.repr 2) tint)
                                    (Econst_int (Int.repr 12) tint) tint)
                                  tuint))))
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'6
                                      (Etempvar _g (tptr (Tunion __305 noattr))))
                                    (Sset _g
                                      (Ebinop Oadd
                                        (Etempvar _t'6 (tptr (Tunion __305 noattr)))
                                        (Econst_int (Int.repr 1) tint)
                                        (tptr (Tunion __305 noattr)))))
                                  (Sset __g__3
                                    (Ecast
                                      (Etempvar _t'6 (tptr (Tunion __305 noattr)))
                                      (tptr (Tunion __305 noattr)))))
                                (Ssequence
                                  (Sassign
                                    (Efield
                                      (Efield
                                        (Ederef
                                          (Etempvar __g__3 (tptr (Tunion __305 noattr)))
                                          (Tunion __305 noattr)) _words
                                        (Tstruct __303 noattr)) _w0 tuint)
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Ebinop Oor
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Econst_int (Int.repr 253) tint)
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
                                                  (Econst_int (Int.repr 3) tint)
                                                  tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 3) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 21) tint)
                                              tuint) tuint) tuint)
                                        (Ecast
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ecast
                                                (Econst_int (Int.repr 2) tint)
                                                tuint)
                                              (Ebinop Osub
                                                (Ebinop Oshl
                                                  (Econst_int (Int.repr 1) tint)
                                                  (Econst_int (Int.repr 2) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 19) tint)
                                            tuint) tuint) tuint)
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Ebinop Osub
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 12) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 0) tint)
                                          tuint) tuint) tuint))
                                  (Ssequence
                                    (Sset _t'22
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _sTextureTransitionID (tarray (tptr tvoid) 4))
                                          (Econst_int (Int.repr 1) tint)
                                          (tptr (tptr tvoid))) (tptr tvoid)))
                                    (Sassign
                                      (Efield
                                        (Efield
                                          (Ederef
                                            (Etempvar __g__3 (tptr (Tunion __305 noattr)))
                                            (Tunion __305 noattr)) _words
                                          (Tstruct __303 noattr)) _w1 tuint)
                                      (Ecast (Etempvar _t'22 (tptr tvoid))
                                        tuint)))))
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'7
                                        (Etempvar _g (tptr (Tunion __305 noattr))))
                                      (Sset _g
                                        (Ebinop Oadd
                                          (Etempvar _t'7 (tptr (Tunion __305 noattr)))
                                          (Econst_int (Int.repr 1) tint)
                                          (tptr (Tunion __305 noattr)))))
                                    (Sset __g__4
                                      (Ecast
                                        (Etempvar _t'7 (tptr (Tunion __305 noattr)))
                                        (tptr (Tunion __305 noattr)))))
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Efield
                                          (Ederef
                                            (Etempvar __g__4 (tptr (Tunion __305 noattr)))
                                            (Tunion __305 noattr)) _words
                                          (Tstruct __303 noattr)) _w0 tuint)
                                      (Ebinop Oor
                                        (Ebinop Oor
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ecast
                                                (Ebinop Oshl
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Econst_int (Int.repr 245) tint)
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
                                                      (Econst_int (Int.repr 3) tint)
                                                      tuint)
                                                    (Ebinop Osub
                                                      (Ebinop Oshl
                                                        (Econst_int (Int.repr 1) tint)
                                                        (Econst_int (Int.repr 3) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 21) tint)
                                                  tuint) tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 2) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 2) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 19) tint)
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
                                                    (Econst_int (Int.repr 9) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 9) tint)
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
                                                  (Econst_int (Int.repr 9) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 0) tint)
                                            tuint) tuint) tuint))
                                    (Sassign
                                      (Efield
                                        (Efield
                                          (Ederef
                                            (Etempvar __g__4 (tptr (Tunion __305 noattr)))
                                            (Tunion __305 noattr)) _words
                                          (Tstruct __303 noattr)) _w1 tuint)
                                      (Ebinop Oor
                                        (Ebinop Oor
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Ebinop Oor
                                                    (Ecast
                                                      (Ebinop Oshl
                                                        (Ebinop Oand
                                                          (Ecast
                                                            (Econst_int (Int.repr 7) tint)
                                                            tuint)
                                                          (Ebinop Osub
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 3) tint)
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
                                                              (Econst_int (Int.repr 4) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Econst_int (Int.repr 20) tint)
                                                        tuint) tuint) tuint)
                                                  (Ecast
                                                    (Ebinop Oshl
                                                      (Ebinop Oand
                                                        (Ecast
                                                          (Ebinop Oor
                                                            (Econst_int (Int.repr 0) tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Ebinop Osub
                                                          (Ebinop Oshl
                                                            (Econst_int (Int.repr 1) tint)
                                                            (Econst_int (Int.repr 2) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint) tuint)
                                                      (Econst_int (Int.repr 18) tint)
                                                      tuint) tuint) tuint)
                                                (Ecast
                                                  (Ebinop Oshl
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Econst_int (Int.repr 6) tint)
                                                        tuint)
                                                      (Ebinop Osub
                                                        (Ebinop Oshl
                                                          (Econst_int (Int.repr 1) tint)
                                                          (Econst_int (Int.repr 4) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 14) tint)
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
                                                        (Econst_int (Int.repr 4) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 10) tint)
                                                  tuint) tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Ebinop Oor
                                                      (Econst_int (Int.repr 0) tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 2) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 8) tint)
                                                tuint) tuint) tuint)
                                          (Ecast
                                            (Ebinop Oshl
                                              (Ebinop Oand
                                                (Ecast
                                                  (Econst_int (Int.repr 5) tint)
                                                  tuint)
                                                (Ebinop Osub
                                                  (Ebinop Oshl
                                                    (Econst_int (Int.repr 1) tint)
                                                    (Econst_int (Int.repr 4) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 4) tint)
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
                                                  (Econst_int (Int.repr 4) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 0) tint)
                                            tuint) tuint) tuint))))
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'8
                                          (Etempvar _g (tptr (Tunion __305 noattr))))
                                        (Sset _g
                                          (Ebinop Oadd
                                            (Etempvar _t'8 (tptr (Tunion __305 noattr)))
                                            (Econst_int (Int.repr 1) tint)
                                            (tptr (Tunion __305 noattr)))))
                                      (Sset __g__5
                                        (Ecast
                                          (Etempvar _t'8 (tptr (Tunion __305 noattr)))
                                          (tptr (Tunion __305 noattr)))))
                                    (Ssequence
                                      (Sassign
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar __g__5 (tptr (Tunion __305 noattr)))
                                              (Tunion __305 noattr)) _words
                                            (Tstruct __303 noattr)) _w0
                                          tuint)
                                        (Ecast
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ecast
                                                (Econst_int (Int.repr 230) tint)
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
                                              (Etempvar __g__5 (tptr (Tunion __305 noattr)))
                                              (Tunion __305 noattr)) _words
                                            (Tstruct __303 noattr)) _w1
                                          tuint)
                                        (Econst_int (Int.repr 0) tint))))
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'9
                                            (Etempvar _g (tptr (Tunion __305 noattr))))
                                          (Sset _g
                                            (Ebinop Oadd
                                              (Etempvar _t'9 (tptr (Tunion __305 noattr)))
                                              (Econst_int (Int.repr 1) tint)
                                              (tptr (Tunion __305 noattr)))))
                                        (Sset __g__6
                                          (Ecast
                                            (Etempvar _t'9 (tptr (Tunion __305 noattr)))
                                            (tptr (Tunion __305 noattr)))))
                                      (Ssequence
                                        (Sassign
                                          (Efield
                                            (Efield
                                              (Ederef
                                                (Etempvar __g__6 (tptr (Tunion __305 noattr)))
                                                (Tunion __305 noattr)) _words
                                              (Tstruct __303 noattr)) _w0
                                            tuint)
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ecast
                                                (Ebinop Oshl
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Econst_int (Int.repr 243) tint)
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
                                                        (Econst_int (Int.repr 12) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 12) tint)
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
                                                      (Econst_int (Int.repr 12) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 0) tint)
                                                tuint) tuint) tuint))
                                        (Ssequence
                                          (Ssequence
                                            (Ssequence
                                              (Sifthenelse (Ebinop Olt
                                                             (Ebinop Osub
                                                               (Ebinop Oshr
                                                                 (Ebinop Oadd
                                                                   (Ebinop Omul
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    tint)
                                                                   (Econst_int (Int.repr 1) tint)
                                                                   tint)
                                                                 (Econst_int (Int.repr 1) tint)
                                                                 tint)
                                                               (Econst_int (Int.repr 1) tint)
                                                               tint)
                                                             (Econst_int (Int.repr 2047) tint)
                                                             tint)
                                                (Sset _t'10
                                                  (Ecast
                                                    (Ebinop Osub
                                                      (Ebinop Oshr
                                                        (Ebinop Oadd
                                                          (Ebinop Omul
                                                            (Econst_int (Int.repr 32) tint)
                                                            (Econst_int (Int.repr 64) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tint))
                                                (Sset _t'10
                                                  (Ecast
                                                    (Econst_int (Int.repr 2047) tint)
                                                    tint)))
                                              (Sifthenelse (Ebinop Ogt
                                                             (Econst_int (Int.repr 1) tint)
                                                             (Ebinop Odiv
                                                               (Ebinop Omul
                                                                 (Econst_int (Int.repr 32) tint)
                                                                 (Econst_int (Int.repr 1) tint)
                                                                 tint)
                                                               (Econst_int (Int.repr 8) tint)
                                                               tint) tint)
                                                (Sset _t'11
                                                  (Ecast
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint))
                                                (Sset _t'11
                                                  (Ecast
                                                    (Ebinop Odiv
                                                      (Ebinop Omul
                                                        (Econst_int (Int.repr 32) tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 8) tint)
                                                      tint) tint))))
                                            (Sifthenelse (Ebinop Ogt
                                                           (Econst_int (Int.repr 1) tint)
                                                           (Ebinop Odiv
                                                             (Ebinop Omul
                                                               (Econst_int (Int.repr 32) tint)
                                                               (Econst_int (Int.repr 1) tint)
                                                               tint)
                                                             (Econst_int (Int.repr 8) tint)
                                                             tint) tint)
                                              (Sset _t'12
                                                (Ecast
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint))
                                              (Sset _t'12
                                                (Ecast
                                                  (Ebinop Odiv
                                                    (Ebinop Omul
                                                      (Econst_int (Int.repr 32) tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 8) tint)
                                                    tint) tint))))
                                          (Sassign
                                            (Efield
                                              (Efield
                                                (Ederef
                                                  (Etempvar __g__6 (tptr (Tunion __305 noattr)))
                                                  (Tunion __305 noattr))
                                                _words
                                                (Tstruct __303 noattr)) _w1
                                              tuint)
                                            (Ebinop Oor
                                              (Ebinop Oor
                                                (Ecast
                                                  (Ebinop Oshl
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Econst_int (Int.repr 7) tint)
                                                        tuint)
                                                      (Ebinop Osub
                                                        (Ebinop Oshl
                                                          (Econst_int (Int.repr 1) tint)
                                                          (Econst_int (Int.repr 3) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 24) tint)
                                                    tuint) tuint)
                                                (Ecast
                                                  (Ebinop Oshl
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Etempvar _t'10 tint)
                                                        tuint)
                                                      (Ebinop Osub
                                                        (Ebinop Oshl
                                                          (Econst_int (Int.repr 1) tint)
                                                          (Econst_int (Int.repr 12) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 12) tint)
                                                    tuint) tuint) tuint)
                                              (Ecast
                                                (Ebinop Oshl
                                                  (Ebinop Oand
                                                    (Ecast
                                                      (Ebinop Odiv
                                                        (Ebinop Osub
                                                          (Ebinop Oadd
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 11) tint)
                                                              tint)
                                                            (Etempvar _t'11 tint)
                                                            tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint)
                                                        (Etempvar _t'12 tint)
                                                        tint) tuint)
                                                    (Ebinop Osub
                                                      (Ebinop Oshl
                                                        (Econst_int (Int.repr 1) tint)
                                                        (Econst_int (Int.repr 12) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 0) tint)
                                                  tuint) tuint) tuint)))))
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'13
                                              (Etempvar _g (tptr (Tunion __305 noattr))))
                                            (Sset _g
                                              (Ebinop Oadd
                                                (Etempvar _t'13 (tptr (Tunion __305 noattr)))
                                                (Econst_int (Int.repr 1) tint)
                                                (tptr (Tunion __305 noattr)))))
                                          (Sset __g__7
                                            (Ecast
                                              (Etempvar _t'13 (tptr (Tunion __305 noattr)))
                                              (tptr (Tunion __305 noattr)))))
                                        (Ssequence
                                          (Sassign
                                            (Efield
                                              (Efield
                                                (Ederef
                                                  (Etempvar __g__7 (tptr (Tunion __305 noattr)))
                                                  (Tunion __305 noattr))
                                                _words
                                                (Tstruct __303 noattr)) _w0
                                              tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 231) tint)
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
                                                  (Etempvar __g__7 (tptr (Tunion __305 noattr)))
                                                  (Tunion __305 noattr))
                                                _words
                                                (Tstruct __303 noattr)) _w1
                                              tuint)
                                            (Econst_int (Int.repr 0) tint))))
                                      (Ssequence
                                        (Ssequence
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'14
                                                (Etempvar _g (tptr (Tunion __305 noattr))))
                                              (Sset _g
                                                (Ebinop Oadd
                                                  (Etempvar _t'14 (tptr (Tunion __305 noattr)))
                                                  (Econst_int (Int.repr 1) tint)
                                                  (tptr (Tunion __305 noattr)))))
                                            (Sset __g__8
                                              (Ecast
                                                (Etempvar _t'14 (tptr (Tunion __305 noattr)))
                                                (tptr (Tunion __305 noattr)))))
                                          (Ssequence
                                            (Sassign
                                              (Efield
                                                (Efield
                                                  (Ederef
                                                    (Etempvar __g__8 (tptr (Tunion __305 noattr)))
                                                    (Tunion __305 noattr))
                                                  _words
                                                  (Tstruct __303 noattr)) _w0
                                                tuint)
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Ebinop Oor
                                                    (Ebinop Oor
                                                      (Ecast
                                                        (Ebinop Oshl
                                                          (Ebinop Oand
                                                            (Ecast
                                                              (Econst_int (Int.repr 245) tint)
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
                                                              (Econst_int (Int.repr 3) tint)
                                                              tuint)
                                                            (Ebinop Osub
                                                              (Ebinop Oshl
                                                                (Econst_int (Int.repr 1) tint)
                                                                (Econst_int (Int.repr 3) tint)
                                                                tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint) tuint)
                                                          (Econst_int (Int.repr 21) tint)
                                                          tuint) tuint)
                                                      tuint)
                                                    (Ecast
                                                      (Ebinop Oshl
                                                        (Ebinop Oand
                                                          (Ecast
                                                            (Econst_int (Int.repr 1) tint)
                                                            tuint)
                                                          (Ebinop Osub
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 2) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Econst_int (Int.repr 19) tint)
                                                        tuint) tuint) tuint)
                                                  (Ecast
                                                    (Ebinop Oshl
                                                      (Ebinop Oand
                                                        (Ecast
                                                          (Ebinop Oshr
                                                            (Ebinop Oadd
                                                              (Ebinop Omul
                                                                (Econst_int (Int.repr 32) tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint)
                                                              (Econst_int (Int.repr 7) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 3) tint)
                                                            tint) tuint)
                                                        (Ebinop Osub
                                                          (Ebinop Oshl
                                                            (Econst_int (Int.repr 1) tint)
                                                            (Econst_int (Int.repr 9) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint) tuint)
                                                      (Econst_int (Int.repr 9) tint)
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
                                                          (Econst_int (Int.repr 9) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 0) tint)
                                                    tuint) tuint) tuint))
                                            (Sassign
                                              (Efield
                                                (Efield
                                                  (Ederef
                                                    (Etempvar __g__8 (tptr (Tunion __305 noattr)))
                                                    (Tunion __305 noattr))
                                                  _words
                                                  (Tstruct __303 noattr)) _w1
                                                tuint)
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Ebinop Oor
                                                    (Ebinop Oor
                                                      (Ebinop Oor
                                                        (Ebinop Oor
                                                          (Ebinop Oor
                                                            (Ecast
                                                              (Ebinop Oshl
                                                                (Ebinop Oand
                                                                  (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                  (Ebinop Osub
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  tuint)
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
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  tuint)
                                                                (Econst_int (Int.repr 20) tint)
                                                                tuint) tuint)
                                                            tuint)
                                                          (Ecast
                                                            (Ebinop Oshl
                                                              (Ebinop Oand
                                                                (Ecast
                                                                  (Ebinop Oor
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  tuint)
                                                                (Ebinop Osub
                                                                  (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint)
                                                                tuint)
                                                              (Econst_int (Int.repr 18) tint)
                                                              tuint) tuint)
                                                          tuint)
                                                        (Ecast
                                                          (Ebinop Oshl
                                                            (Ebinop Oand
                                                              (Ecast
                                                                (Econst_int (Int.repr 6) tint)
                                                                tuint)
                                                              (Ebinop Osub
                                                                (Ebinop Oshl
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (Econst_int (Int.repr 4) tint)
                                                                  tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint) tuint)
                                                            (Econst_int (Int.repr 14) tint)
                                                            tuint) tuint)
                                                        tuint)
                                                      (Ecast
                                                        (Ebinop Oshl
                                                          (Ebinop Oand
                                                            (Ecast
                                                              (Econst_int (Int.repr 0) tint)
                                                              tuint)
                                                            (Ebinop Osub
                                                              (Ebinop Oshl
                                                                (Econst_int (Int.repr 1) tint)
                                                                (Econst_int (Int.repr 4) tint)
                                                                tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint) tuint)
                                                          (Econst_int (Int.repr 10) tint)
                                                          tuint) tuint)
                                                      tuint)
                                                    (Ecast
                                                      (Ebinop Oshl
                                                        (Ebinop Oand
                                                          (Ecast
                                                            (Ebinop Oor
                                                              (Econst_int (Int.repr 0) tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint) tuint)
                                                          (Ebinop Osub
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tint)
                                                              (Econst_int (Int.repr 2) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint) tuint)
                                                        (Econst_int (Int.repr 8) tint)
                                                        tuint) tuint) tuint)
                                                  (Ecast
                                                    (Ebinop Oshl
                                                      (Ebinop Oand
                                                        (Ecast
                                                          (Econst_int (Int.repr 5) tint)
                                                          tuint)
                                                        (Ebinop Osub
                                                          (Ebinop Oshl
                                                            (Econst_int (Int.repr 1) tint)
                                                            (Econst_int (Int.repr 4) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint) tuint)
                                                      (Econst_int (Int.repr 4) tint)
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
                                                          (Econst_int (Int.repr 4) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 0) tint)
                                                    tuint) tuint) tuint))))
                                        (Ssequence
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'15
                                                (Etempvar _g (tptr (Tunion __305 noattr))))
                                              (Sset _g
                                                (Ebinop Oadd
                                                  (Etempvar _t'15 (tptr (Tunion __305 noattr)))
                                                  (Econst_int (Int.repr 1) tint)
                                                  (tptr (Tunion __305 noattr)))))
                                            (Sset __g__9
                                              (Ecast
                                                (Etempvar _t'15 (tptr (Tunion __305 noattr)))
                                                (tptr (Tunion __305 noattr)))))
                                          (Ssequence
                                            (Sassign
                                              (Efield
                                                (Efield
                                                  (Ederef
                                                    (Etempvar __g__9 (tptr (Tunion __305 noattr)))
                                                    (Tunion __305 noattr))
                                                  _words
                                                  (Tstruct __303 noattr)) _w0
                                                tuint)
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Ecast
                                                    (Ebinop Oshl
                                                      (Ebinop Oand
                                                        (Ecast
                                                          (Econst_int (Int.repr 242) tint)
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
                                                            (Econst_int (Int.repr 12) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint) tuint)
                                                      (Econst_int (Int.repr 12) tint)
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
                                                          (Econst_int (Int.repr 12) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 0) tint)
                                                    tuint) tuint) tuint))
                                            (Sassign
                                              (Efield
                                                (Efield
                                                  (Ederef
                                                    (Etempvar __g__9 (tptr (Tunion __305 noattr)))
                                                    (Tunion __305 noattr))
                                                  _words
                                                  (Tstruct __303 noattr)) _w1
                                                tuint)
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Ecast
                                                    (Ebinop Oshl
                                                      (Ebinop Oand
                                                        (Ecast
                                                          (Econst_int (Int.repr 0) tint)
                                                          tuint)
                                                        (Ebinop Osub
                                                          (Ebinop Oshl
                                                            (Econst_int (Int.repr 1) tint)
                                                            (Econst_int (Int.repr 3) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint) tuint)
                                                      (Econst_int (Int.repr 24) tint)
                                                      tuint) tuint)
                                                  (Ecast
                                                    (Ebinop Oshl
                                                      (Ebinop Oand
                                                        (Ecast
                                                          (Ebinop Oshl
                                                            (Ebinop Osub
                                                              (Econst_int (Int.repr 32) tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint)
                                                            (Econst_int (Int.repr 2) tint)
                                                            tint) tuint)
                                                        (Ebinop Osub
                                                          (Ebinop Oshl
                                                            (Econst_int (Int.repr 1) tint)
                                                            (Econst_int (Int.repr 12) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint) tuint)
                                                      (Econst_int (Int.repr 12) tint)
                                                      tuint) tuint) tuint)
                                                (Ecast
                                                  (Ebinop Oshl
                                                    (Ebinop Oand
                                                      (Ecast
                                                        (Ebinop Oshl
                                                          (Ebinop Osub
                                                            (Econst_int (Int.repr 64) tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint)
                                                          (Econst_int (Int.repr 2) tint)
                                                          tint) tuint)
                                                      (Ebinop Osub
                                                        (Ebinop Oshl
                                                          (Econst_int (Int.repr 1) tint)
                                                          (Econst_int (Int.repr 12) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 0) tint)
                                                    tuint) tuint) tuint))))))))))
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'16
                                      (Etempvar _g (tptr (Tunion __305 noattr))))
                                    (Sset _g
                                      (Ebinop Oadd
                                        (Etempvar _t'16 (tptr (Tunion __305 noattr)))
                                        (Econst_int (Int.repr 1) tint)
                                        (tptr (Tunion __305 noattr)))))
                                  (Sset __g__10
                                    (Ecast
                                      (Etempvar _t'16 (tptr (Tunion __305 noattr)))
                                      (tptr (Tunion __305 noattr)))))
                                (Ssequence
                                  (Sassign
                                    (Efield
                                      (Efield
                                        (Ederef
                                          (Etempvar __g__10 (tptr (Tunion __305 noattr)))
                                          (Tunion __305 noattr)) _words
                                        (Tstruct __303 noattr)) _w0 tuint)
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Ebinop Oor
                                          (Ebinop Oor
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 215) tint)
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
                                                    (Econst_int (Int.repr 3) tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) tuint)
                                              (Econst_int (Int.repr 11) tint)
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
                                                  (Econst_int (Int.repr 3) tint)
                                                  tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) tuint)
                                            (Econst_int (Int.repr 8) tint)
                                            tuint) tuint) tuint)
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Econst_int (Int.repr 1) tint)
                                              tuint)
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
                                          (Etempvar __g__10 (tptr (Tunion __305 noattr)))
                                          (Tunion __305 noattr)) _words
                                        (Tstruct __303 noattr)) _w1 tuint)
                                    (Ebinop Oor
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Econst_int (Int.repr 65535) tint)
                                              tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 16) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 16) tint)
                                          tuint) tuint)
                                      (Ecast
                                        (Ebinop Oshl
                                          (Ebinop Oand
                                            (Ecast
                                              (Econst_int (Int.repr 65535) tint)
                                              tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 16) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 0) tint)
                                          tuint) tuint) tuint))))
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'17
                                        (Etempvar _g (tptr (Tunion __305 noattr))))
                                      (Sset _g
                                        (Ebinop Oadd
                                          (Etempvar _t'17 (tptr (Tunion __305 noattr)))
                                          (Econst_int (Int.repr 1) tint)
                                          (tptr (Tunion __305 noattr)))))
                                    (Sset __g__11
                                      (Ecast
                                        (Etempvar _t'17 (tptr (Tunion __305 noattr)))
                                        (tptr (Tunion __305 noattr)))))
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Efield
                                          (Ederef
                                            (Etempvar __g__11 (tptr (Tunion __305 noattr)))
                                            (Tunion __305 noattr)) _words
                                          (Tstruct __303 noattr)) _w0 tuint)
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
                                                  (Econst_int (Int.repr 4) tint)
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
                                                  (Econst_int (Int.repr 4) tint)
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
                                            (Etempvar __g__11 (tptr (Tunion __305 noattr)))
                                            (Tunion __305 noattr)) _words
                                          (Tstruct __303 noattr)) _w1 tuint)
                                      (Ecast
                                        (Ecast
                                          (Etempvar _verts (tptr (Tunion __219 noattr)))
                                          tuint) tuint))))
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'18
                                          (Etempvar _g (tptr (Tunion __305 noattr))))
                                        (Sset _g
                                          (Ebinop Oadd
                                            (Etempvar _t'18 (tptr (Tunion __305 noattr)))
                                            (Econst_int (Int.repr 1) tint)
                                            (tptr (Tunion __305 noattr)))))
                                      (Sset __g__12
                                        (Ecast
                                          (Etempvar _t'18 (tptr (Tunion __305 noattr)))
                                          (tptr (Tunion __305 noattr)))))
                                    (Ssequence
                                      (Sassign
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar __g__12 (tptr (Tunion __305 noattr)))
                                              (Tunion __305 noattr)) _words
                                            (Tstruct __303 noattr)) _w0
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
                                              (Etempvar __g__12 (tptr (Tunion __305 noattr)))
                                              (Tunion __305 noattr)) _words
                                            (Tstruct __303 noattr)) _w1
                                          tuint)
                                        (Ecast
                                          (Evar _dl_draw_quad_verts_0123 (tarray (Tunion __305 noattr) 0))
                                          tuint))))
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'19
                                            (Etempvar _g (tptr (Tunion __305 noattr))))
                                          (Sset _g
                                            (Ebinop Oadd
                                              (Etempvar _t'19 (tptr (Tunion __305 noattr)))
                                              (Econst_int (Int.repr 1) tint)
                                              (tptr (Tunion __305 noattr)))))
                                        (Sset __g__13
                                          (Ecast
                                            (Etempvar _t'19 (tptr (Tunion __305 noattr)))
                                            (tptr (Tunion __305 noattr)))))
                                      (Ssequence
                                        (Sassign
                                          (Efield
                                            (Efield
                                              (Ederef
                                                (Etempvar __g__13 (tptr (Tunion __305 noattr)))
                                                (Tunion __305 noattr)) _words
                                              (Tstruct __303 noattr)) _w0
                                            tuint)
                                          (Ebinop Oor
                                            (Ebinop Oor
                                              (Ebinop Oor
                                                (Ebinop Oor
                                                  (Ecast
                                                    (Ebinop Oshl
                                                      (Ebinop Oand
                                                        (Ecast
                                                          (Econst_int (Int.repr 215) tint)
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
                                                          (Econst_int (Int.repr 3) tint)
                                                          tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint) tuint)
                                                    (Econst_int (Int.repr 11) tint)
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
                                                        (Econst_int (Int.repr 3) tint)
                                                        tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint) tuint)
                                                  (Econst_int (Int.repr 8) tint)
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
                                                (Etempvar __g__13 (tptr (Tunion __305 noattr)))
                                                (Tunion __305 noattr)) _words
                                              (Tstruct __303 noattr)) _w1
                                            tuint)
                                          (Ebinop Oor
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 65535) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 16) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 16) tint)
                                                tuint) tuint)
                                            (Ecast
                                              (Ebinop Oshl
                                                (Ebinop Oand
                                                  (Ecast
                                                    (Econst_int (Int.repr 65535) tint)
                                                    tuint)
                                                  (Ebinop Osub
                                                    (Ebinop Oshl
                                                      (Econst_int (Int.repr 1) tint)
                                                      (Econst_int (Int.repr 16) tint)
                                                      tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) tuint)
                                                (Econst_int (Int.repr 0) tint)
                                                tuint) tuint) tuint))))
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'20
                                              (Etempvar _g (tptr (Tunion __305 noattr))))
                                            (Sset _g
                                              (Ebinop Oadd
                                                (Etempvar _t'20 (tptr (Tunion __305 noattr)))
                                                (Econst_int (Int.repr 1) tint)
                                                (tptr (Tunion __305 noattr)))))
                                          (Sset __g__14
                                            (Ecast
                                              (Etempvar _t'20 (tptr (Tunion __305 noattr)))
                                              (tptr (Tunion __305 noattr)))))
                                        (Ssequence
                                          (Sassign
                                            (Efield
                                              (Efield
                                                (Ederef
                                                  (Etempvar __g__14 (tptr (Tunion __305 noattr)))
                                                  (Tunion __305 noattr))
                                                _words
                                                (Tstruct __303 noattr)) _w0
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
                                                  (Etempvar __g__14 (tptr (Tunion __305 noattr)))
                                                  (Tunion __305 noattr))
                                                _words
                                                (Tstruct __303 noattr)) _w1
                                              tuint)
                                            (Ecast
                                              (Evar _dl_screen_transition_end (tarray (Tunion __305 noattr) 0))
                                              tuint))))
                                      (Ssequence
                                        (Sset __g__15
                                          (Ecast
                                            (Etempvar _g (tptr (Tunion __305 noattr)))
                                            (tptr (Tunion __305 noattr))))
                                        (Ssequence
                                          (Sassign
                                            (Efield
                                              (Efield
                                                (Ederef
                                                  (Etempvar __g__15 (tptr (Tunion __305 noattr)))
                                                  (Tunion __305 noattr))
                                                _words
                                                (Tstruct __303 noattr)) _w0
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
                                                  (Etempvar __g__15 (tptr (Tunion __305 noattr)))
                                                  (Tunion __305 noattr))
                                                _words
                                                (Tstruct __303 noattr)) _w1
                                              tuint)
                                            (Econst_int (Int.repr 0) tint)))))))))))))))))
            (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid))))))
        (Sreturn (Some (Etempvar _dlist (tptr (Tunion __305 noattr)))))))))
|}.

Definition f_geo_cannon_circle_base := {|
  fn_return := (tptr (Tunion __305 noattr));
  fn_callconv := cc_default;
  fn_params := ((_callContext, tint) ::
                (_node, (tptr (Tstruct _GraphNode noattr))) ::
                (_mtx, (tptr tvoid)) :: nil);
  fn_vars := nil;
  fn_temps := ((_graphNode, (tptr (Tstruct _GraphNodeGenerated noattr))) ::
               (_dlist, (tptr (Tunion __305 noattr))) :: (_t'3, tint) ::
               (_t'2, tint) :: (_t'1, (tptr (Tunion __305 noattr))) ::
               (_t'8, (tptr (Tstruct _Area noattr))) :: (_t'7, tuchar) ::
               (_t'6, (tptr (Tstruct _Camera noattr))) ::
               (_t'5, (tptr (Tstruct _Area noattr))) :: (_t'4, tshort) ::
               nil);
  fn_body :=
(Ssequence
  (Sset _graphNode
    (Ecast (Etempvar _node (tptr (Tstruct _GraphNode noattr)))
      (tptr (Tstruct _GraphNodeGenerated noattr))))
  (Ssequence
    (Sset _dlist (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
    (Ssequence
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop Oeq (Etempvar _callContext tint)
                         (Econst_int (Int.repr 1) tint) tint)
            (Ssequence
              (Sset _t'8 (Evar _gCurrentArea (tptr (Tstruct _Area noattr))))
              (Sset _t'2
                (Ecast
                  (Ebinop One (Etempvar _t'8 (tptr (Tstruct _Area noattr)))
                    (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                  tbool)))
            (Sset _t'2 (Econst_int (Int.repr 0) tint)))
          (Sifthenelse (Etempvar _t'2 tint)
            (Ssequence
              (Sset _t'5 (Evar _gCurrentArea (tptr (Tstruct _Area noattr))))
              (Ssequence
                (Sset _t'6
                  (Efield
                    (Ederef (Etempvar _t'5 (tptr (Tstruct _Area noattr)))
                      (Tstruct _Area noattr)) _camera
                    (tptr (Tstruct _Camera noattr))))
                (Ssequence
                  (Sset _t'7
                    (Efield
                      (Ederef (Etempvar _t'6 (tptr (Tstruct _Camera noattr)))
                        (Tstruct _Camera noattr)) _mode tuchar))
                  (Sset _t'3
                    (Ecast
                      (Ebinop Oeq (Etempvar _t'7 tuchar)
                        (Econst_int (Int.repr 10) tint) tint) tbool)))))
            (Sset _t'3 (Econst_int (Int.repr 0) tint))))
        (Sifthenelse (Etempvar _t'3 tint)
          (Ssequence
            (Ssequence
              (Sset _t'4
                (Efield
                  (Efield
                    (Efield
                      (Ederef
                        (Etempvar _graphNode (tptr (Tstruct _GraphNodeGenerated noattr)))
                        (Tstruct _GraphNodeGenerated noattr)) _fnNode
                      (Tstruct _FnGraphNode noattr)) _node
                    (Tstruct _GraphNode noattr)) _flags tshort))
              (Sassign
                (Efield
                  (Efield
                    (Efield
                      (Ederef
                        (Etempvar _graphNode (tptr (Tstruct _GraphNodeGenerated noattr)))
                        (Tstruct _GraphNodeGenerated noattr)) _fnNode
                      (Tstruct _FnGraphNode noattr)) _node
                    (Tstruct _GraphNode noattr)) _flags tshort)
                (Ebinop Oor
                  (Ebinop Oand (Etempvar _t'4 tshort)
                    (Econst_int (Int.repr 255) tint) tint)
                  (Econst_int (Int.repr 1280) tint) tint)))
            (Ssequence
              (Scall (Some _t'1)
                (Evar _render_cannon_circle_base (Tfunction nil
                                                   (tptr (Tunion __305 noattr))
                                                   cc_default)) nil)
              (Sset _dlist (Etempvar _t'1 (tptr (Tunion __305 noattr))))))
          Sskip))
      (Sreturn (Some (Etempvar _dlist (tptr (Tunion __305 noattr))))))))
|}.

Definition composites : list composite_definition :=
(Composite __215 Struct
   (Member_plain _ob (tarray tshort 3) :: Member_plain _flag tushort ::
    Member_plain _tc (tarray tshort 2) ::
    Member_plain _cn (tarray tuchar 4) :: nil)
   noattr ::
 Composite __217 Struct
   (Member_plain _ob (tarray tshort 3) :: Member_plain _flag tushort ::
    Member_plain _tc (tarray tshort 2) ::
    Member_plain _n (tarray tschar 3) :: Member_plain _a tuchar :: nil)
   noattr ::
 Composite __219 Union
   (Member_plain _v (Tstruct __215 noattr) ::
    Member_plain _n (Tstruct __217 noattr) ::
    Member_plain _force_structure_alignment tlong :: nil)
   noattr ::
 Composite __225 Struct
   (Member_plain _flag tuchar :: Member_plain _v (tarray tuchar 3) :: nil)
   noattr ::
 Composite __266 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _par I32 Unsigned noattr 8 false ::
    Member_bitfield _len I32 Unsigned noattr 16 false ::
    Member_plain _addr tuint :: nil)
   noattr ::
 Composite __268 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad I32 Signed noattr 24 false ::
    Member_plain _tri (Tstruct __225 noattr) :: nil)
   noattr ::
 Composite __270 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad1 I32 Signed noattr 24 false ::
    Member_bitfield _pad2 I32 Signed noattr 24 false ::
    Member_bitfield _param I8 Unsigned noattr 8 false :: nil)
   noattr ::
 Composite __272 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad0 I32 Signed noattr 8 false ::
    Member_bitfield _mw_index I32 Signed noattr 8 false ::
    Member_bitfield _number I32 Signed noattr 8 false ::
    Member_bitfield _pad1 I32 Signed noattr 8 false ::
    Member_bitfield _base I32 Signed noattr 24 false :: nil)
   noattr ::
 Composite __274 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad0 I32 Signed noattr 8 false ::
    Member_bitfield _sft I32 Signed noattr 8 false ::
    Member_bitfield _len I32 Signed noattr 8 false ::
    Member_bitfield _data I32 Unsigned noattr 32 false :: nil)
   noattr ::
 Composite __276 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad0 I32 Signed noattr 8 false ::
    Member_bitfield _sft I32 Signed noattr 8 false ::
    Member_bitfield _len I32 Signed noattr 8 false ::
    Member_bitfield _data I32 Unsigned noattr 32 false :: nil)
   noattr ::
 Composite __278 Struct
   (Member_plain _cmd tuchar :: Member_plain _lodscale tuchar ::
    Member_plain _tile tuchar :: Member_plain _on tuchar ::
    Member_plain _s tushort :: Member_plain _t tushort :: nil)
   noattr ::
 Composite __280 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad I32 Signed noattr 24 false ::
    Member_plain _line (Tstruct __225 noattr) :: nil)
   noattr ::
 Composite __282 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _pad1 I32 Signed noattr 24 false ::
    Member_plain _pad2 tshort :: Member_plain _scale tshort :: nil)
   noattr ::
 Composite __284 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _fmt I32 Unsigned noattr 3 false ::
    Member_bitfield _siz I32 Unsigned noattr 2 false ::
    Member_bitfield _pad I32 Unsigned noattr 7 false ::
    Member_bitfield _wd I32 Unsigned noattr 12 false ::
    Member_plain _dram tuint :: nil)
   noattr ::
 Composite __286 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _muxs0 I32 Unsigned noattr 24 false ::
    Member_bitfield _muxs1 I32 Unsigned noattr 32 false :: nil)
   noattr ::
 Composite __288 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_plain _pad tuchar :: Member_plain _prim_min_level tuchar ::
    Member_plain _prim_level tuchar :: Member_plain _color tuint :: nil)
   noattr ::
 Composite __290 Struct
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
 Composite __292 Struct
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
 Composite __294 Struct
   (Member_bitfield _cmd I32 Signed noattr 8 false ::
    Member_bitfield _sl I32 Unsigned noattr 12 false ::
    Member_bitfield _tl I32 Unsigned noattr 12 false ::
    Member_bitfield _pad I32 Signed noattr 5 false ::
    Member_bitfield _tile I32 Unsigned noattr 3 false ::
    Member_bitfield _sh I32 Unsigned noattr 12 false ::
    Member_bitfield _th I32 Unsigned noattr 12 false :: nil)
   noattr ::
 Composite __303 Struct
   (Member_plain _w0 tuint :: Member_plain _w1 tuint :: nil)
   noattr ::
 Composite __305 Union
   (Member_plain _words (Tstruct __303 noattr) ::
    Member_plain _dma (Tstruct __266 noattr) ::
    Member_plain _tri (Tstruct __268 noattr) ::
    Member_plain _line (Tstruct __280 noattr) ::
    Member_plain _popmtx (Tstruct __270 noattr) ::
    Member_plain _segment (Tstruct __272 noattr) ::
    Member_plain _setothermodeH (Tstruct __276 noattr) ::
    Member_plain _setothermodeL (Tstruct __274 noattr) ::
    Member_plain _texture (Tstruct __278 noattr) ::
    Member_plain _perspnorm (Tstruct __282 noattr) ::
    Member_plain _setimg (Tstruct __284 noattr) ::
    Member_plain _setcombine (Tstruct __286 noattr) ::
    Member_plain _setcolor (Tstruct __288 noattr) ::
    Member_plain _fillrect (Tstruct __290 noattr) ::
    Member_plain _settile (Tstruct __292 noattr) ::
    Member_plain _loadtile (Tstruct __294 noattr) ::
    Member_plain _settilesize (Tstruct __294 noattr) ::
    Member_plain _loadtlut (Tstruct __294 noattr) ::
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
               nil) (tptr (Tunion __305 noattr)) cc_default)) :: nil)
   noattr ::
 Composite _GraphNodeRoot Struct
   (Member_plain _node (Tstruct _GraphNode noattr) ::
    Member_plain _areaIndex tuchar :: Member_plain _unk15 tschar ::
    Member_plain _x tshort :: Member_plain _y tshort ::
    Member_plain _width tshort :: Member_plain _height tshort ::
    Member_plain _numViews tshort ::
    Member_plain _views (tptr (tptr (Tstruct _GraphNode noattr))) :: nil)
   noattr ::
 Composite _GraphNodeGenerated Struct
   (Member_plain _fnNode (Tstruct _FnGraphNode noattr) ::
    Member_plain _parameter tuint :: nil)
   noattr ::
 Composite _Camera Struct
   (Member_plain _mode tuchar :: Member_plain _defMode tuchar ::
    Member_plain _yaw tshort :: Member_plain _focus (tarray tfloat 3) ::
    Member_plain _pos (tarray tfloat 3) ::
    Member_plain _unusedVec1 (tarray tfloat 3) ::
    Member_plain _areaCenX tfloat :: Member_plain _areaCenZ tfloat ::
    Member_plain _cutscene tuchar ::
    Member_plain _filler1 (tarray tuchar 8) ::
    Member_plain _nextYaw tshort ::
    Member_plain _filler2 (tarray tuchar 40) ::
    Member_plain _doorStatus tuchar :: Member_plain _areaCenY tfloat :: nil)
   noattr ::
 Composite _WarpNode Struct
   (Member_plain _id tuchar :: Member_plain _destLevel tuchar ::
    Member_plain _destArea tuchar :: Member_plain _destNode tuchar :: nil)
   noattr ::
 Composite _ObjectWarpNode Struct
   (Member_plain _node (Tstruct _WarpNode noattr) ::
    Member_plain _object (tptr (Tstruct _Object noattr)) ::
    Member_plain _next (tptr (Tstruct _ObjectWarpNode noattr)) :: nil)
   noattr ::
 Composite _InstantWarp Struct
   (Member_plain _id tuchar :: Member_plain _area tuchar ::
    Member_plain _displacement (tarray tshort 3) :: nil)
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
 Composite _UnusedArea28 Struct
   (Member_plain _unk00 tshort :: Member_plain _unk02 tshort ::
    Member_plain _unk04 tshort :: Member_plain _unk06 tshort ::
    Member_plain _unk08 tshort :: nil)
   noattr ::
 Composite _Whirlpool Struct
   (Member_plain _pos (tarray tshort 3) :: Member_plain _strength tshort ::
    nil)
   noattr ::
 Composite _Area Struct
   (Member_plain _index tschar :: Member_plain _flags tschar ::
    Member_plain _terrainType tushort ::
    Member_plain _unk04 (tptr (Tstruct _GraphNodeRoot noattr)) ::
    Member_plain _terrainData (tptr tshort) ::
    Member_plain _surfaceRooms (tptr tschar) ::
    Member_plain _macroObjects (tptr tshort) ::
    Member_plain _warpNodes (tptr (Tstruct _ObjectWarpNode noattr)) ::
    Member_plain _paintingWarpNodes (tptr (Tstruct _WarpNode noattr)) ::
    Member_plain _instantWarps (tptr (Tstruct _InstantWarp noattr)) ::
    Member_plain _objectSpawnInfos (tptr (Tstruct _SpawnInfo noattr)) ::
    Member_plain _camera (tptr (Tstruct _Camera noattr)) ::
    Member_plain _unused (tptr (Tstruct _UnusedArea28 noattr)) ::
    Member_plain _whirlpools (tarray (tptr (Tstruct _Whirlpool noattr)) 2) ::
    Member_plain _dialog (tarray tuchar 2) ::
    Member_plain _musicParam tushort :: Member_plain _musicParam2 tushort ::
    nil)
   noattr ::
 Composite _WarpTransitionData Struct
   (Member_plain _red tuchar :: Member_plain _green tuchar ::
    Member_plain _blue tuchar :: Member_plain _startTexRadius tshort ::
    Member_plain _endTexRadius tshort :: Member_plain _startTexX tshort ::
    Member_plain _startTexY tshort :: Member_plain _endTexX tshort ::
    Member_plain _endTexY tshort :: Member_plain _texTimer tshort :: nil)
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
 (_alloc_display_list,
   Gfun(External (EF_external "alloc_display_list"
                   (mksignature (AST.Xint :: nil) AST.Xptr cc_default))
     (tuint :: nil) (tptr tvoid) cc_default)) ::
 (_gCurrentArea, Gvar v_gCurrentArea) :: (_gSineTable, Gvar v_gSineTable) ::
 (_atan2s,
   Gfun(External (EF_external "atan2s"
                   (mksignature (AST.Xsingle :: AST.Xsingle :: nil)
                     AST.Xint16signed cc_default)) (tfloat :: tfloat :: nil)
     tshort cc_default)) :: (_gDisplayListHead, Gvar v_gDisplayListHead) ::
 (_make_vertex,
   Gfun(External (EF_external "make_vertex"
                   (mksignature
                     (AST.Xptr :: AST.Xint :: AST.Xint16signed ::
                      AST.Xint16signed :: AST.Xint16signed ::
                      AST.Xint16signed :: AST.Xint16signed ::
                      AST.Xint8unsigned :: AST.Xint8unsigned ::
                      AST.Xint8unsigned :: AST.Xint8unsigned :: nil)
                     AST.Xvoid cc_default))
     ((tptr (Tunion __219 noattr)) :: tint :: tshort :: tshort :: tshort ::
      tshort :: tshort :: tuchar :: tuchar :: tuchar :: tuchar :: nil) tvoid
     cc_default)) ::
 (_round_float,
   Gfun(External (EF_external "round_float"
                   (mksignature (AST.Xsingle :: nil) AST.Xint16signed
                     cc_default)) (tfloat :: nil) tshort cc_default)) ::
 (_texture_transition_star_half, Gvar v_texture_transition_star_half) ::
 (_texture_transition_circle_half, Gvar v_texture_transition_circle_half) ::
 (_texture_transition_mario, Gvar v_texture_transition_mario) ::
 (_texture_transition_bowser_half, Gvar v_texture_transition_bowser_half) ::
 (_dl_proj_mtx_fullscreen, Gvar v_dl_proj_mtx_fullscreen) ::
 (_dl_draw_quad_verts_0123, Gvar v_dl_draw_quad_verts_0123) ::
 (_dl_screen_transition_end, Gvar v_dl_screen_transition_end) ::
 (_dl_transition_draw_filled_region, Gvar v_dl_transition_draw_filled_region) ::
 (_sTransitionColorFadeCount, Gvar v_sTransitionColorFadeCount) ::
 (_sTransitionTextureFadeCount, Gvar v_sTransitionTextureFadeCount) ::
 (_set_and_reset_transition_fade_timer, Gfun(Internal f_set_and_reset_transition_fade_timer)) ::
 (_set_transition_color_fade_alpha, Gfun(Internal f_set_transition_color_fade_alpha)) ::
 (_vertex_transition_color, Gfun(Internal f_vertex_transition_color)) ::
 (_dl_transition_color, Gfun(Internal f_dl_transition_color)) ::
 (_render_fade_transition_from_color, Gfun(Internal f_render_fade_transition_from_color)) ::
 (_render_fade_transition_into_color, Gfun(Internal f_render_fade_transition_into_color)) ::
 (_calc_tex_transition_radius, Gfun(Internal f_calc_tex_transition_radius)) ::
 (_calc_tex_transition_time, Gfun(Internal f_calc_tex_transition_time)) ::
 (_convert_tex_transition_angle_to_pos, Gfun(Internal f_convert_tex_transition_angle_to_pos)) ::
 (_center_tex_transition_x, Gfun(Internal f_center_tex_transition_x)) ::
 (_center_tex_transition_y, Gfun(Internal f_center_tex_transition_y)) ::
 (_make_tex_transition_vertex, Gfun(Internal f_make_tex_transition_vertex)) ::
 (_load_tex_transition_vertex, Gfun(Internal f_load_tex_transition_vertex)) ::
 (_sTextureTransitionID, Gvar v_sTextureTransitionID) ::
 (_render_textured_transition, Gfun(Internal f_render_textured_transition)) ::
 (_render_screen_transition, Gfun(Internal f_render_screen_transition)) ::
 (_render_cannon_circle_base, Gfun(Internal f_render_cannon_circle_base)) ::
 (_geo_cannon_circle_base, Gfun(Internal f_geo_cannon_circle_base)) :: nil).

Definition public_idents : list ident :=
(_geo_cannon_circle_base :: _render_cannon_circle_base ::
 _render_screen_transition :: _render_textured_transition ::
 _sTextureTransitionID :: _load_tex_transition_vertex ::
 _make_tex_transition_vertex :: _center_tex_transition_y ::
 _center_tex_transition_x :: _convert_tex_transition_angle_to_pos ::
 _calc_tex_transition_time :: _calc_tex_transition_radius ::
 _render_fade_transition_into_color :: _render_fade_transition_from_color ::
 _dl_transition_color :: _vertex_transition_color ::
 _set_transition_color_fade_alpha :: _set_and_reset_transition_fade_timer ::
 _sTransitionTextureFadeCount :: _sTransitionColorFadeCount ::
 _dl_transition_draw_filled_region :: _dl_screen_transition_end ::
 _dl_draw_quad_verts_0123 :: _dl_proj_mtx_fullscreen ::
 _texture_transition_bowser_half :: _texture_transition_mario ::
 _texture_transition_circle_half :: _texture_transition_star_half ::
 _round_float :: _make_vertex :: _gDisplayListHead :: _atan2s ::
 _gSineTable :: _gCurrentArea :: _alloc_display_list :: _sqrtf ::
 ___builtin_debug :: ___builtin_sync_fetch_and_add ::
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


