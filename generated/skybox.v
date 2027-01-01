(* ======================================================================
   GENERATED FILE -- DO NOT EDIT.
   Produced by: pipeline/clightgen.sh
   From source: vendor/sm64/src/game/skybox.c
   clightgen:   The CompCert CompCert AST generator, version 3.15
   Flags:       -normalize -nostdinc -fstruct-passing -Ivendor/sm64/include -Ivendor/sm64/build/us -Ivendor/sm64/build/us/include -Ivendor/sm64/src -Ivendor/sm64 -Ivendor/sm64/include/libc -DVERSION_US=1 -DF3DEX_GBI_2=1 -DF3DEX_GBI_SHARED=1 -D_FINALROM=1 -DTARGET_N64=1 -DNON_MATCHING=1 -DAVOID_UB=1 -D_LANGUAGE_C=1 -include pipeline/proof_n64.h (+ __stringlit_ -> __stringlit_skybox_)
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
  Definition source_file := "vendor/sm64/src/game/skybox.c".
  Definition normalized := true.
End Info.

Definition _Skybox : ident := $"Skybox".
Definition __459 : ident := $"_anon_c9b4bb0e4774".
Definition __461 : ident := $"_anon_e8b0a4cbb468".
Definition __463 : ident := $"_anon_3c05f577debd".
Definition __469 : ident := $"_anon_492449ad5917".
Definition __472 : ident := $"_anon_6379328cdf8f".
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
Definition _addr : ident := $"addr".
Definition _alloc_display_list : ident := $"alloc_display_list".
Definition _atan2s : ident := $"atan2s".
Definition _background : ident := $"background".
Definition _base : ident := $"base".
Definition _bbh_skybox_ptrlist : ident := $"bbh_skybox_ptrlist".
Definition _bidw_skybox_ptrlist : ident := $"bidw_skybox_ptrlist".
Definition _bitfs_skybox_ptrlist : ident := $"bitfs_skybox_ptrlist".
Definition _bits_skybox_ptrlist : ident := $"bits_skybox_ptrlist".
Definition _bottom : ident := $"bottom".
Definition _calculate_skybox_scaled_x : ident := $"calculate_skybox_scaled_x".
Definition _calculate_skybox_scaled_y : ident := $"calculate_skybox_scaled_y".
Definition _cameraFaceX : ident := $"cameraFaceX".
Definition _cameraFaceY : ident := $"cameraFaceY".
Definition _cameraFaceZ : ident := $"cameraFaceZ".
Definition _ccm_skybox_ptrlist : ident := $"ccm_skybox_ptrlist".
Definition _cloud_floor_skybox_ptrlist : ident := $"cloud_floor_skybox_ptrlist".
Definition _clouds_skybox_ptrlist : ident := $"clouds_skybox_ptrlist".
Definition _cmd : ident := $"cmd".
Definition _cn : ident := $"cn".
Definition _col : ident := $"col".
Definition _color : ident := $"color".
Definition _colorIndex : ident := $"colorIndex".
Definition _create_skybox_facing_camera : ident := $"create_skybox_facing_camera".
Definition _create_skybox_ortho_matrix : ident := $"create_skybox_ortho_matrix".
Definition _cs : ident := $"cs".
Definition _ct : ident := $"ct".
Definition _data : ident := $"data".
Definition _degreesToScale : ident := $"degreesToScale".
Definition _dlCommandCount : ident := $"dlCommandCount".
Definition _dl_draw_quad_verts_0123 : ident := $"dl_draw_quad_verts_0123".
Definition _dl_skybox_begin : ident := $"dl_skybox_begin".
Definition _dl_skybox_end : ident := $"dl_skybox_end".
Definition _dl_skybox_tile_tex_settings : ident := $"dl_skybox_tile_tex_settings".
Definition _dlist : ident := $"dlist".
Definition _dma : ident := $"dma".
Definition _dram : ident := $"dram".
Definition _draw_skybox_tile_grid : ident := $"draw_skybox_tile_grid".
Definition _fillrect : ident := $"fillrect".
Definition _flag : ident := $"flag".
Definition _fmt : ident := $"fmt".
Definition _focX : ident := $"focX".
Definition _focY : ident := $"focY".
Definition _focZ : ident := $"focZ".
Definition _force_structure_alignment : ident := $"force_structure_alignment".
Definition _fov : ident := $"fov".
Definition _gCurrSaveFileNum : ident := $"gCurrSaveFileNum".
Definition _get_top_left_tile_idx : ident := $"get_top_left_tile_idx".
Definition _guOrtho : ident := $"guOrtho".
Definition _init_skybox_display_list : ident := $"init_skybox_display_list".
Definition _left : ident := $"left".
Definition _len : ident := $"len".
Definition _line : ident := $"line".
Definition _loadtile : ident := $"loadtile".
Definition _loadtlut : ident := $"loadtlut".
Definition _lodscale : ident := $"lodscale".
Definition _m : ident := $"m".
Definition _main : ident := $"main".
Definition _make_skybox_rect : ident := $"make_skybox_rect".
Definition _make_vertex : ident := $"make_vertex".
Definition _masks : ident := $"masks".
Definition _maskt : ident := $"maskt".
Definition _ms : ident := $"ms".
Definition _mt : ident := $"mt".
Definition _mtx : ident := $"mtx".
Definition _muxs0 : ident := $"muxs0".
Definition _muxs1 : ident := $"muxs1".
Definition _mw_index : ident := $"mw_index".
Definition _n : ident := $"n".
Definition _number : ident := $"number".
Definition _ob : ident := $"ob".
Definition _on : ident := $"on".
Definition _ortho : ident := $"ortho".
Definition _pad : ident := $"pad".
Definition _pad0 : ident := $"pad0".
Definition _pad1 : ident := $"pad1".
Definition _pad2 : ident := $"pad2".
Definition _palette : ident := $"palette".
Definition _par : ident := $"par".
Definition _param : ident := $"param".
Definition _perspnorm : ident := $"perspnorm".
Definition _pitch : ident := $"pitch".
Definition _pitchInDegrees : ident := $"pitchInDegrees".
Definition _player : ident := $"player".
Definition _popmtx : ident := $"popmtx".
Definition _posX : ident := $"posX".
Definition _posY : ident := $"posY".
Definition _posZ : ident := $"posZ".
Definition _prim_level : ident := $"prim_level".
Definition _prim_min_level : ident := $"prim_min_level".
Definition _right : ident := $"right".
Definition _round_float : ident := $"round_float".
Definition _roundedY : ident := $"roundedY".
Definition _row : ident := $"row".
Definition _s : ident := $"s".
Definition _sSkyBoxInfo : ident := $"sSkyBoxInfo".
Definition _sSkyboxColors : ident := $"sSkyboxColors".
Definition _sSkyboxTextures : ident := $"sSkyboxTextures".
Definition _save_file_get_star_flags : ident := $"save_file_get_star_flags".
Definition _scale : ident := $"scale".
Definition _scaledX : ident := $"scaledX".
Definition _scaledY : ident := $"scaledY".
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
Definition _shifts : ident := $"shifts".
Definition _shiftt : ident := $"shiftt".
Definition _siz : ident := $"siz".
Definition _skybox : ident := $"skybox".
Definition _sl : ident := $"sl".
Definition _sqrtf : ident := $"sqrtf".
Definition _ssl_skybox_ptrlist : ident := $"ssl_skybox_ptrlist".
Definition _t : ident := $"t".
Definition _tc : ident := $"tc".
Definition _texture : ident := $"texture".
Definition _th : ident := $"th".
Definition _tile : ident := $"tile".
Definition _tileCol : ident := $"tileCol".
Definition _tileIndex : ident := $"tileIndex".
Definition _tileRow : ident := $"tileRow".
Definition _tl : ident := $"tl".
Definition _tmem : ident := $"tmem".
Definition _top : ident := $"top".
Definition _tri : ident := $"tri".
Definition _upperLeftTile : ident := $"upperLeftTile".
Definition _v : ident := $"v".
Definition _vertices : ident := $"vertices".
Definition _verts : ident := $"verts".
Definition _w0 : ident := $"w0".
Definition _w1 : ident := $"w1".
Definition _water_skybox_ptrlist : ident := $"water_skybox_ptrlist".
Definition _wd : ident := $"wd".
Definition _wdw_skybox_ptrlist : ident := $"wdw_skybox_ptrlist".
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
Definition _yawScaled : ident := $"yawScaled".
Definition _t'1 : ident := 128%positive.
Definition _t'10 : ident := 137%positive.
Definition _t'11 : ident := 138%positive.
Definition _t'12 : ident := 139%positive.
Definition _t'13 : ident := 140%positive.
Definition _t'14 : ident := 141%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition v_gCurrSaveFileNum := {|
  gvar_info := tshort;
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

Definition v_dl_skybox_begin := {|
  gvar_info := (tarray (Tunion $"_anon_131e7c54ee22" noattr) 6);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_dl_skybox_tile_tex_settings := {|
  gvar_info := (tarray (Tunion $"_anon_131e7c54ee22" noattr) 6);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_dl_skybox_end := {|
  gvar_info := (tarray (Tunion $"_anon_131e7c54ee22" noattr) 5);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_sSkyBoxInfo := {|
  gvar_info := (tarray (Tstruct _Skybox noattr) 2);
  gvar_init := (Init_space 32 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_bbh_skybox_ptrlist := {|
  gvar_info := (tarray (tptr tuchar) 80);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_bidw_skybox_ptrlist := {|
  gvar_info := (tarray (tptr tuchar) 80);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_bitfs_skybox_ptrlist := {|
  gvar_info := (tarray (tptr tuchar) 80);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_bits_skybox_ptrlist := {|
  gvar_info := (tarray (tptr tuchar) 80);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_ccm_skybox_ptrlist := {|
  gvar_info := (tarray (tptr tuchar) 80);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_cloud_floor_skybox_ptrlist := {|
  gvar_info := (tarray (tptr tuchar) 80);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_clouds_skybox_ptrlist := {|
  gvar_info := (tarray (tptr tuchar) 80);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_ssl_skybox_ptrlist := {|
  gvar_info := (tarray (tptr tuchar) 80);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_water_skybox_ptrlist := {|
  gvar_info := (tarray (tptr tuchar) 80);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_wdw_skybox_ptrlist := {|
  gvar_info := (tarray (tptr tuchar) 80);
  gvar_init := nil;
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_sSkyboxTextures := {|
  gvar_info := (tarray (tptr (tarray (tptr tuchar) 80)) 10);
  gvar_init := (Init_addrof _water_skybox_ptrlist (Ptrofs.repr 0) ::
                Init_addrof _bitfs_skybox_ptrlist (Ptrofs.repr 0) ::
                Init_addrof _wdw_skybox_ptrlist (Ptrofs.repr 0) ::
                Init_addrof _cloud_floor_skybox_ptrlist (Ptrofs.repr 0) ::
                Init_addrof _ccm_skybox_ptrlist (Ptrofs.repr 0) ::
                Init_addrof _ssl_skybox_ptrlist (Ptrofs.repr 0) ::
                Init_addrof _bbh_skybox_ptrlist (Ptrofs.repr 0) ::
                Init_addrof _bidw_skybox_ptrlist (Ptrofs.repr 0) ::
                Init_addrof _clouds_skybox_ptrlist (Ptrofs.repr 0) ::
                Init_addrof _bits_skybox_ptrlist (Ptrofs.repr 0) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_sSkyboxColors := {|
  gvar_info := (tarray (tarray tuchar 3) 2);
  gvar_init := (Init_int8 (Int.repr 80) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 90) :: Init_int8 (Int.repr 255) ::
                Init_int8 (Int.repr 255) :: Init_int8 (Int.repr 255) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition f_calculate_skybox_scaled_x := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_player, tschar) :: (_fov, tfloat) :: nil);
  fn_vars := nil;
  fn_temps := ((_yaw, tfloat) :: (_yawScaled, tfloat) :: (_scaledX, tint) ::
               (_t'1, tushort) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'1
      (Efield
        (Ederef
          (Ebinop Oadd
            (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
            (Etempvar _player tschar) (tptr (Tstruct _Skybox noattr)))
          (Tstruct _Skybox noattr)) _yaw tushort))
    (Sset _yaw (Ecast (Etempvar _t'1 tushort) tfloat)))
  (Ssequence
    (Sset _yawScaled
      (Ecast
        (Ebinop Odiv
          (Ebinop Omul
            (Ebinop Omul (Econst_int (Int.repr 320) tint)
              (Econst_float (Float.of_bits (Int64.repr 4645040803167600640)) tdouble)
              tdouble) (Etempvar _yaw tfloat) tdouble)
          (Ebinop Omul (Etempvar _fov tfloat)
            (Econst_float (Float.of_bits (Int64.repr 4679240012837945344)) tdouble)
            tdouble) tdouble) tfloat))
    (Ssequence
      (Sset _scaledX
        (Ecast
          (Ebinop Oadd (Etempvar _yawScaled tfloat)
            (Econst_float (Float.of_bits (Int64.repr 4602678819172646912)) tdouble)
            tdouble) tint))
      (Ssequence
        (Sifthenelse (Ebinop Ogt (Etempvar _scaledX tint)
                       (Ebinop Omul (Econst_int (Int.repr 4) tint)
                         (Econst_int (Int.repr 320) tint) tint) tint)
          (Sset _scaledX
            (Ebinop Osub (Etempvar _scaledX tint)
              (Ebinop Omul
                (Ebinop Odiv (Etempvar _scaledX tint)
                  (Ebinop Omul (Econst_int (Int.repr 4) tint)
                    (Econst_int (Int.repr 320) tint) tint) tint)
                (Ebinop Omul (Econst_int (Int.repr 4) tint)
                  (Econst_int (Int.repr 320) tint) tint) tint) tint))
          Sskip)
        (Sreturn (Some (Ebinop Osub
                         (Ebinop Omul (Econst_int (Int.repr 4) tint)
                           (Econst_int (Int.repr 320) tint) tint)
                         (Etempvar _scaledX tint) tint)))))))
|}.

Definition f_calculate_skybox_scaled_y := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_player, tschar) :: (_fov, tfloat) :: nil);
  fn_vars := nil;
  fn_temps := ((_pitchInDegrees, tfloat) :: (_degreesToScale, tfloat) ::
               (_roundedY, tint) :: (_scaledY, tint) :: (_t'1, tshort) ::
               (_t'2, tshort) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'2
      (Efield
        (Ederef
          (Ebinop Oadd
            (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
            (Etempvar _player tschar) (tptr (Tstruct _Skybox noattr)))
          (Tstruct _Skybox noattr)) _pitch tshort))
    (Sset _pitchInDegrees
      (Ecast
        (Ebinop Odiv
          (Ebinop Omul (Ecast (Etempvar _t'2 tshort) tfloat)
            (Econst_float (Float.of_bits (Int64.repr 4645040803167600640)) tdouble)
            tdouble)
          (Econst_float (Float.of_bits (Int64.repr 4679239875398991872)) tdouble)
          tdouble) tfloat)))
  (Ssequence
    (Sset _degreesToScale
      (Ecast
        (Ebinop Odiv
          (Ebinop Omul
            (Econst_single (Float32.of_bits (Int.repr 1135869952)) tfloat)
            (Etempvar _pitchInDegrees tfloat) tfloat)
          (Econst_float (Float.of_bits (Int64.repr 4636033603912859648)) tdouble)
          tdouble) tfloat))
    (Ssequence
      (Ssequence
        (Scall (Some _t'1)
          (Evar _round_float (Tfunction (tfloat :: nil) tshort cc_default))
          ((Etempvar _degreesToScale tfloat) :: nil))
        (Sset _roundedY (Etempvar _t'1 tshort)))
      (Ssequence
        (Sset _scaledY
          (Ebinop Oadd (Etempvar _roundedY tint)
            (Ebinop Omul (Econst_int (Int.repr 5) tint)
              (Ebinop Odiv (Econst_int (Int.repr 240) tint)
                (Econst_int (Int.repr 2) tint) tint) tint) tint))
        (Ssequence
          (Sifthenelse (Ebinop Ogt (Etempvar _scaledY tint)
                         (Ebinop Omul (Econst_int (Int.repr 4) tint)
                           (Econst_int (Int.repr 240) tint) tint) tint)
            (Sset _scaledY
              (Ebinop Omul (Econst_int (Int.repr 4) tint)
                (Econst_int (Int.repr 240) tint) tint))
            Sskip)
          (Ssequence
            (Sifthenelse (Ebinop Olt (Etempvar _scaledY tint)
                           (Econst_int (Int.repr 240) tint) tint)
              (Sset _scaledY (Econst_int (Int.repr 240) tint))
              Sskip)
            (Sreturn (Some (Etempvar _scaledY tint)))))))))
|}.

Definition f_get_top_left_tile_idx := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_player, tschar) :: nil);
  fn_vars := nil;
  fn_temps := ((_tileCol, tint) :: (_tileRow, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'2
      (Efield
        (Ederef
          (Ebinop Oadd
            (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
            (Etempvar _player tschar) (tptr (Tstruct _Skybox noattr)))
          (Tstruct _Skybox noattr)) _scaledX tint))
    (Sset _tileCol
      (Ebinop Odiv (Etempvar _t'2 tint)
        (Ebinop Odiv (Econst_int (Int.repr 320) tint)
          (Econst_int (Int.repr 2) tint) tint) tint)))
  (Ssequence
    (Ssequence
      (Sset _t'1
        (Efield
          (Ederef
            (Ebinop Oadd
              (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
              (Etempvar _player tschar) (tptr (Tstruct _Skybox noattr)))
            (Tstruct _Skybox noattr)) _scaledY tint))
      (Sset _tileRow
        (Ebinop Odiv
          (Ebinop Osub
            (Ebinop Omul (Econst_int (Int.repr 4) tint)
              (Econst_int (Int.repr 240) tint) tint) (Etempvar _t'1 tint)
            tint)
          (Ebinop Odiv (Econst_int (Int.repr 240) tint)
            (Econst_int (Int.repr 2) tint) tint) tint)))
    (Sreturn (Some (Ebinop Oadd
                     (Ebinop Omul (Etempvar _tileRow tint)
                       (Econst_int (Int.repr 10) tint) tint)
                     (Etempvar _tileCol tint) tint)))))
|}.

Definition f_make_skybox_rect := {|
  fn_return := (tptr (Tunion __463 noattr));
  fn_callconv := cc_default;
  fn_params := ((_tileIndex, tint) :: (_colorIndex, tschar) :: nil);
  fn_vars := nil;
  fn_temps := ((_verts, (tptr (Tunion __463 noattr))) :: (_x, tshort) ::
               (_y, tshort) :: (_t'1, (tptr tvoid)) :: (_t'13, tuchar) ::
               (_t'12, tuchar) :: (_t'11, tuchar) :: (_t'10, tuchar) ::
               (_t'9, tuchar) :: (_t'8, tuchar) :: (_t'7, tuchar) ::
               (_t'6, tuchar) :: (_t'5, tuchar) :: (_t'4, tuchar) ::
               (_t'3, tuchar) :: (_t'2, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _alloc_display_list (Tfunction (tuint :: nil) (tptr tvoid)
                                  cc_default))
      ((Ebinop Omul (Econst_int (Int.repr 4) tint)
         (Esizeof (Tunion __463 noattr) tuint) tuint) :: nil))
    (Sset _verts (Etempvar _t'1 (tptr tvoid))))
  (Ssequence
    (Sset _x
      (Ecast
        (Ebinop Omul
          (Ebinop Omod (Etempvar _tileIndex tint)
            (Econst_int (Int.repr 10) tint) tint)
          (Ebinop Odiv (Econst_int (Int.repr 320) tint)
            (Econst_int (Int.repr 2) tint) tint) tint) tshort))
    (Ssequence
      (Sset _y
        (Ecast
          (Ebinop Osub
            (Ebinop Omul (Econst_int (Int.repr 4) tint)
              (Econst_int (Int.repr 240) tint) tint)
            (Ebinop Omul
              (Ebinop Odiv (Etempvar _tileIndex tint)
                (Econst_int (Int.repr 10) tint) tint)
              (Ebinop Odiv (Econst_int (Int.repr 240) tint)
                (Econst_int (Int.repr 2) tint) tint) tint) tint) tshort))
      (Ssequence
        (Sifthenelse (Ebinop One
                       (Etempvar _verts (tptr (Tunion __463 noattr)))
                       (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                       tint)
          (Ssequence
            (Ssequence
              (Sset _t'11
                (Ederef
                  (Ebinop Oadd
                    (Ederef
                      (Ebinop Oadd
                        (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                        (Etempvar _colorIndex tschar)
                        (tptr (tarray tuchar 3))) (tarray tuchar 3))
                    (Econst_int (Int.repr 0) tint) (tptr tuchar)) tuchar))
              (Ssequence
                (Sset _t'12
                  (Ederef
                    (Ebinop Oadd
                      (Ederef
                        (Ebinop Oadd
                          (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                          (Etempvar _colorIndex tschar)
                          (tptr (tarray tuchar 3))) (tarray tuchar 3))
                      (Econst_int (Int.repr 1) tint) (tptr tuchar)) tuchar))
                (Ssequence
                  (Sset _t'13
                    (Ederef
                      (Ebinop Oadd
                        (Ederef
                          (Ebinop Oadd
                            (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                            (Etempvar _colorIndex tschar)
                            (tptr (tarray tuchar 3))) (tarray tuchar 3))
                        (Econst_int (Int.repr 2) tint) (tptr tuchar)) tuchar))
                  (Scall None
                    (Evar _make_vertex (Tfunction
                                         ((tptr (Tunion __463 noattr)) ::
                                          tint :: tshort :: tshort ::
                                          tshort :: tshort :: tshort ::
                                          tuchar :: tuchar :: tuchar ::
                                          tuchar :: nil) tvoid cc_default))
                    ((Etempvar _verts (tptr (Tunion __463 noattr))) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Etempvar _x tshort) :: (Etempvar _y tshort) ::
                     (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Etempvar _t'11 tuchar) :: (Etempvar _t'12 tuchar) ::
                     (Etempvar _t'13 tuchar) ::
                     (Econst_int (Int.repr 255) tint) :: nil)))))
            (Ssequence
              (Ssequence
                (Sset _t'8
                  (Ederef
                    (Ebinop Oadd
                      (Ederef
                        (Ebinop Oadd
                          (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                          (Etempvar _colorIndex tschar)
                          (tptr (tarray tuchar 3))) (tarray tuchar 3))
                      (Econst_int (Int.repr 0) tint) (tptr tuchar)) tuchar))
                (Ssequence
                  (Sset _t'9
                    (Ederef
                      (Ebinop Oadd
                        (Ederef
                          (Ebinop Oadd
                            (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                            (Etempvar _colorIndex tschar)
                            (tptr (tarray tuchar 3))) (tarray tuchar 3))
                        (Econst_int (Int.repr 1) tint) (tptr tuchar)) tuchar))
                  (Ssequence
                    (Sset _t'10
                      (Ederef
                        (Ebinop Oadd
                          (Ederef
                            (Ebinop Oadd
                              (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                              (Etempvar _colorIndex tschar)
                              (tptr (tarray tuchar 3))) (tarray tuchar 3))
                          (Econst_int (Int.repr 2) tint) (tptr tuchar))
                        tuchar))
                    (Scall None
                      (Evar _make_vertex (Tfunction
                                           ((tptr (Tunion __463 noattr)) ::
                                            tint :: tshort :: tshort ::
                                            tshort :: tshort :: tshort ::
                                            tuchar :: tuchar :: tuchar ::
                                            tuchar :: nil) tvoid cc_default))
                      ((Etempvar _verts (tptr (Tunion __463 noattr))) ::
                       (Econst_int (Int.repr 1) tint) ::
                       (Etempvar _x tshort) ::
                       (Ebinop Osub (Etempvar _y tshort)
                         (Ebinop Odiv (Econst_int (Int.repr 240) tint)
                           (Econst_int (Int.repr 2) tint) tint) tint) ::
                       (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                       (Econst_int (Int.repr 0) tint) ::
                       (Ebinop Oshl (Econst_int (Int.repr 31) tint)
                         (Econst_int (Int.repr 5) tint) tint) ::
                       (Etempvar _t'8 tuchar) :: (Etempvar _t'9 tuchar) ::
                       (Etempvar _t'10 tuchar) ::
                       (Econst_int (Int.repr 255) tint) :: nil)))))
              (Ssequence
                (Ssequence
                  (Sset _t'5
                    (Ederef
                      (Ebinop Oadd
                        (Ederef
                          (Ebinop Oadd
                            (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                            (Etempvar _colorIndex tschar)
                            (tptr (tarray tuchar 3))) (tarray tuchar 3))
                        (Econst_int (Int.repr 0) tint) (tptr tuchar)) tuchar))
                  (Ssequence
                    (Sset _t'6
                      (Ederef
                        (Ebinop Oadd
                          (Ederef
                            (Ebinop Oadd
                              (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                              (Etempvar _colorIndex tschar)
                              (tptr (tarray tuchar 3))) (tarray tuchar 3))
                          (Econst_int (Int.repr 1) tint) (tptr tuchar))
                        tuchar))
                    (Ssequence
                      (Sset _t'7
                        (Ederef
                          (Ebinop Oadd
                            (Ederef
                              (Ebinop Oadd
                                (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                                (Etempvar _colorIndex tschar)
                                (tptr (tarray tuchar 3))) (tarray tuchar 3))
                            (Econst_int (Int.repr 2) tint) (tptr tuchar))
                          tuchar))
                      (Scall None
                        (Evar _make_vertex (Tfunction
                                             ((tptr (Tunion __463 noattr)) ::
                                              tint :: tshort :: tshort ::
                                              tshort :: tshort :: tshort ::
                                              tuchar :: tuchar :: tuchar ::
                                              tuchar :: nil) tvoid
                                             cc_default))
                        ((Etempvar _verts (tptr (Tunion __463 noattr))) ::
                         (Econst_int (Int.repr 2) tint) ::
                         (Ebinop Oadd (Etempvar _x tshort)
                           (Ebinop Odiv (Econst_int (Int.repr 320) tint)
                             (Econst_int (Int.repr 2) tint) tint) tint) ::
                         (Ebinop Osub (Etempvar _y tshort)
                           (Ebinop Odiv (Econst_int (Int.repr 240) tint)
                             (Econst_int (Int.repr 2) tint) tint) tint) ::
                         (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                         (Ebinop Oshl (Econst_int (Int.repr 31) tint)
                           (Econst_int (Int.repr 5) tint) tint) ::
                         (Ebinop Oshl (Econst_int (Int.repr 31) tint)
                           (Econst_int (Int.repr 5) tint) tint) ::
                         (Etempvar _t'5 tuchar) :: (Etempvar _t'6 tuchar) ::
                         (Etempvar _t'7 tuchar) ::
                         (Econst_int (Int.repr 255) tint) :: nil)))))
                (Ssequence
                  (Sset _t'2
                    (Ederef
                      (Ebinop Oadd
                        (Ederef
                          (Ebinop Oadd
                            (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                            (Etempvar _colorIndex tschar)
                            (tptr (tarray tuchar 3))) (tarray tuchar 3))
                        (Econst_int (Int.repr 0) tint) (tptr tuchar)) tuchar))
                  (Ssequence
                    (Sset _t'3
                      (Ederef
                        (Ebinop Oadd
                          (Ederef
                            (Ebinop Oadd
                              (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                              (Etempvar _colorIndex tschar)
                              (tptr (tarray tuchar 3))) (tarray tuchar 3))
                          (Econst_int (Int.repr 1) tint) (tptr tuchar))
                        tuchar))
                    (Ssequence
                      (Sset _t'4
                        (Ederef
                          (Ebinop Oadd
                            (Ederef
                              (Ebinop Oadd
                                (Evar _sSkyboxColors (tarray (tarray tuchar 3) 2))
                                (Etempvar _colorIndex tschar)
                                (tptr (tarray tuchar 3))) (tarray tuchar 3))
                            (Econst_int (Int.repr 2) tint) (tptr tuchar))
                          tuchar))
                      (Scall None
                        (Evar _make_vertex (Tfunction
                                             ((tptr (Tunion __463 noattr)) ::
                                              tint :: tshort :: tshort ::
                                              tshort :: tshort :: tshort ::
                                              tuchar :: tuchar :: tuchar ::
                                              tuchar :: nil) tvoid
                                             cc_default))
                        ((Etempvar _verts (tptr (Tunion __463 noattr))) ::
                         (Econst_int (Int.repr 3) tint) ::
                         (Ebinop Oadd (Etempvar _x tshort)
                           (Ebinop Odiv (Econst_int (Int.repr 320) tint)
                             (Econst_int (Int.repr 2) tint) tint) tint) ::
                         (Etempvar _y tshort) ::
                         (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
                         (Ebinop Oshl (Econst_int (Int.repr 31) tint)
                           (Econst_int (Int.repr 5) tint) tint) ::
                         (Econst_int (Int.repr 0) tint) ::
                         (Etempvar _t'2 tuchar) :: (Etempvar _t'3 tuchar) ::
                         (Etempvar _t'4 tuchar) ::
                         (Econst_int (Int.repr 255) tint) :: nil))))))))
          Sskip)
        (Sreturn (Some (Etempvar _verts (tptr (Tunion __463 noattr)))))))))
|}.

Definition f_draw_skybox_tile_grid := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_dlist, (tptr (tptr (Tunion __549 noattr)))) ::
                (_background, tschar) :: (_player, tschar) ::
                (_colorIndex, tschar) :: nil);
  fn_vars := nil;
  fn_temps := ((_row, tint) :: (_col, tint) :: (_tileIndex, tint) ::
               (_texture, (tptr tuchar)) ::
               (_vertices, (tptr (Tunion __463 noattr))) ::
               (__g, (tptr (Tunion __549 noattr))) ::
               (__g__1, (tptr (Tunion __549 noattr))) ::
               (__g__2, (tptr (Tunion __549 noattr))) ::
               (__g__3, (tptr (Tunion __549 noattr))) ::
               (__g__4, (tptr (Tunion __549 noattr))) ::
               (__g__5, (tptr (Tunion __549 noattr))) ::
               (__g__6, (tptr (Tunion __549 noattr))) ::
               (_t'12, (tptr (Tunion __549 noattr))) ::
               (_t'11, (tptr (Tunion __549 noattr))) :: (_t'10, tint) ::
               (_t'9, tint) :: (_t'8, tint) ::
               (_t'7, (tptr (Tunion __549 noattr))) ::
               (_t'6, (tptr (Tunion __549 noattr))) ::
               (_t'5, (tptr (Tunion __549 noattr))) ::
               (_t'4, (tptr (Tunion __549 noattr))) ::
               (_t'3, (tptr (Tunion __549 noattr))) ::
               (_t'2, (tptr (Tunion __463 noattr))) ::
               (_t'1, (tptr tvoid)) :: (_t'14, tint) ::
               (_t'13, (tptr (tarray (tptr tuchar) 80))) :: nil);
  fn_body :=
(Ssequence
  (Sset _row (Econst_int (Int.repr 0) tint))
  (Sloop
    (Ssequence
      (Sifthenelse (Ebinop Olt (Etempvar _row tint)
                     (Econst_int (Int.repr 3) tint) tint)
        Sskip
        Sbreak)
      (Ssequence
        (Sset _col (Econst_int (Int.repr 0) tint))
        (Sloop
          (Ssequence
            (Sifthenelse (Ebinop Olt (Etempvar _col tint)
                           (Econst_int (Int.repr 3) tint) tint)
              Sskip
              Sbreak)
            (Ssequence
              (Ssequence
                (Sset _t'14
                  (Efield
                    (Ederef
                      (Ebinop Oadd
                        (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
                        (Etempvar _player tschar)
                        (tptr (Tstruct _Skybox noattr)))
                      (Tstruct _Skybox noattr)) _upperLeftTile tint))
                (Sset _tileIndex
                  (Ebinop Oadd
                    (Ebinop Oadd (Etempvar _t'14 tint)
                      (Ebinop Omul (Etempvar _row tint)
                        (Econst_int (Int.repr 10) tint) tint) tint)
                    (Etempvar _col tint) tint)))
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sset _t'13
                      (Ederef
                        (Ebinop Oadd
                          (Evar _sSkyboxTextures (tarray (tptr (tarray (tptr tuchar) 80)) 10))
                          (Etempvar _background tschar)
                          (tptr (tptr (tarray (tptr tuchar) 80))))
                        (tptr (tarray (tptr tuchar) 80))))
                    (Scall (Some _t'1)
                      (Evar _segmented_to_virtual (Tfunction
                                                    ((tptr tvoid) :: nil)
                                                    (tptr tvoid) cc_default))
                      ((Etempvar _t'13 (tptr (tarray (tptr tuchar) 80))) ::
                       nil)))
                  (Sset _texture
                    (Ederef
                      (Ebinop Oadd
                        (Ederef
                          (Ecast (Etempvar _t'1 (tptr tvoid))
                            (tptr (tarray (tptr tuchar) 80)))
                          (tarray (tptr tuchar) 80))
                        (Etempvar _tileIndex tint) (tptr (tptr tuchar)))
                      (tptr tuchar))))
                (Ssequence
                  (Ssequence
                    (Scall (Some _t'2)
                      (Evar _make_skybox_rect (Tfunction
                                                (tint :: tschar :: nil)
                                                (tptr (Tunion __463 noattr))
                                                cc_default))
                      ((Etempvar _tileIndex tint) ::
                       (Etempvar _colorIndex tschar) :: nil))
                    (Sset _vertices
                      (Etempvar _t'2 (tptr (Tunion __463 noattr)))))
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'3
                              (Ederef
                                (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                (tptr (Tunion __549 noattr))))
                            (Sassign
                              (Ederef
                                (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                (tptr (Tunion __549 noattr)))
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
                                            (Econst_int (Int.repr 3) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 21) tint) tuint)
                                    tuint) tuint)
                                (Ecast
                                  (Ebinop Oshl
                                    (Ebinop Oand
                                      (Ecast (Econst_int (Int.repr 2) tint)
                                        tuint)
                                      (Ebinop Osub
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 1) tint)
                                          (Econst_int (Int.repr 2) tint)
                                          tint)
                                        (Econst_int (Int.repr 1) tint) tint)
                                      tuint) (Econst_int (Int.repr 19) tint)
                                    tuint) tuint) tuint)
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast
                                      (Ebinop Osub
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 1) tint) tint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 12) tint) tint)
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
                            (Ecast (Etempvar _texture (tptr tuchar)) tuint))))
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Sset _t'4
                                (Ederef
                                  (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                  (tptr (Tunion __549 noattr))))
                              (Sassign
                                (Ederef
                                  (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                  (tptr (Tunion __549 noattr)))
                                (Ebinop Oadd
                                  (Etempvar _t'4 (tptr (Tunion __549 noattr)))
                                  (Econst_int (Int.repr 1) tint)
                                  (tptr (Tunion __549 noattr)))))
                            (Sset __g__1
                              (Ecast
                                (Etempvar _t'4 (tptr (Tunion __549 noattr)))
                                (tptr (Tunion __549 noattr)))))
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
                                    (Ecast (Econst_int (Int.repr 232) tint)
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
                              (Econst_int (Int.repr 0) tint))))
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Sset _t'5
                                  (Ederef
                                    (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                    (tptr (Tunion __549 noattr))))
                                (Sassign
                                  (Ederef
                                    (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                    (tptr (Tunion __549 noattr)))
                                  (Ebinop Oadd
                                    (Etempvar _t'5 (tptr (Tunion __549 noattr)))
                                    (Econst_int (Int.repr 1) tint)
                                    (tptr (Tunion __549 noattr)))))
                              (Sset __g__2
                                (Ecast
                                  (Etempvar _t'5 (tptr (Tunion __549 noattr)))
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
                                                (Econst_int (Int.repr 0) tint)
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
                                        (Econst_int (Int.repr 9) tint) tuint)
                                      tuint) tuint)
                                  (Ecast
                                    (Ebinop Oshl
                                      (Ebinop Oand
                                        (Ecast (Econst_int (Int.repr 0) tint)
                                          tuint)
                                        (Ebinop Osub
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 1) tint)
                                            (Econst_int (Int.repr 9) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 0) tint) tuint)
                                    tuint) tuint))
                              (Sassign
                                (Efield
                                  (Efield
                                    (Ederef
                                      (Etempvar __g__2 (tptr (Tunion __549 noattr)))
                                      (Tunion __549 noattr)) _words
                                    (Tstruct __547 noattr)) _w1 tuint)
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
                                                    (Econst_int (Int.repr 0) tint)
                                                    tuint)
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
                                                  (Econst_int (Int.repr 0) tint)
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
                                              (Econst_int (Int.repr 0) tint)
                                              tuint)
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
                                            (Econst_int (Int.repr 0) tint)
                                            tuint)
                                          (Ebinop Osub
                                            (Ebinop Oshl
                                              (Econst_int (Int.repr 1) tint)
                                              (Econst_int (Int.repr 4) tint)
                                              tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint) tuint)
                                        (Econst_int (Int.repr 4) tint) tuint)
                                      tuint) tuint)
                                  (Ecast
                                    (Ebinop Oshl
                                      (Ebinop Oand
                                        (Ecast (Econst_int (Int.repr 0) tint)
                                          tuint)
                                        (Ebinop Osub
                                          (Ebinop Oshl
                                            (Econst_int (Int.repr 1) tint)
                                            (Econst_int (Int.repr 4) tint)
                                            tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint) tuint)
                                      (Econst_int (Int.repr 0) tint) tuint)
                                    tuint) tuint))))
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'6
                                    (Ederef
                                      (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                      (tptr (Tunion __549 noattr))))
                                  (Sassign
                                    (Ederef
                                      (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                      (tptr (Tunion __549 noattr)))
                                    (Ebinop Oadd
                                      (Etempvar _t'6 (tptr (Tunion __549 noattr)))
                                      (Econst_int (Int.repr 1) tint)
                                      (tptr (Tunion __549 noattr)))))
                                (Sset __g__3
                                  (Ecast
                                    (Etempvar _t'6 (tptr (Tunion __549 noattr)))
                                    (tptr (Tunion __549 noattr)))))
                              (Ssequence
                                (Sassign
                                  (Efield
                                    (Efield
                                      (Ederef
                                        (Etempvar __g__3 (tptr (Tunion __549 noattr)))
                                        (Tunion __549 noattr)) _words
                                      (Tstruct __547 noattr)) _w0 tuint)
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
                                      (Econst_int (Int.repr 24) tint) tuint)
                                    tuint))
                                (Sassign
                                  (Efield
                                    (Efield
                                      (Ederef
                                        (Etempvar __g__3 (tptr (Tunion __549 noattr)))
                                        (Tunion __549 noattr)) _words
                                      (Tstruct __547 noattr)) _w1 tuint)
                                  (Econst_int (Int.repr 0) tint))))
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'7
                                    (Ederef
                                      (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                      (tptr (Tunion __549 noattr))))
                                  (Sassign
                                    (Ederef
                                      (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                      (tptr (Tunion __549 noattr)))
                                    (Ebinop Oadd
                                      (Etempvar _t'7 (tptr (Tunion __549 noattr)))
                                      (Econst_int (Int.repr 1) tint)
                                      (tptr (Tunion __549 noattr)))))
                                (Sset __g__4
                                  (Ecast
                                    (Etempvar _t'7 (tptr (Tunion __549 noattr)))
                                    (tptr (Tunion __549 noattr)))))
                              (Ssequence
                                (Sassign
                                  (Efield
                                    (Efield
                                      (Ederef
                                        (Etempvar __g__4 (tptr (Tunion __549 noattr)))
                                        (Tunion __549 noattr)) _words
                                      (Tstruct __547 noattr)) _w0 tuint)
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
                                        (Econst_int (Int.repr 0) tint) tuint)
                                      tuint) tuint))
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Sifthenelse (Ebinop Olt
                                                     (Ebinop Osub
                                                       (Ebinop Omul
                                                         (Econst_int (Int.repr 32) tint)
                                                         (Econst_int (Int.repr 32) tint)
                                                         tint)
                                                       (Econst_int (Int.repr 1) tint)
                                                       tint)
                                                     (Econst_int (Int.repr 2047) tint)
                                                     tint)
                                        (Sset _t'8
                                          (Ecast
                                            (Ebinop Osub
                                              (Ebinop Omul
                                                (Econst_int (Int.repr 32) tint)
                                                (Econst_int (Int.repr 32) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tint))
                                        (Sset _t'8
                                          (Ecast
                                            (Econst_int (Int.repr 2047) tint)
                                            tint)))
                                      (Sifthenelse (Ebinop Ogt
                                                     (Econst_int (Int.repr 1) tint)
                                                     (Ebinop Odiv
                                                       (Ebinop Omul
                                                         (Econst_int (Int.repr 32) tint)
                                                         (Econst_int (Int.repr 2) tint)
                                                         tint)
                                                       (Econst_int (Int.repr 8) tint)
                                                       tint) tint)
                                        (Sset _t'9
                                          (Ecast
                                            (Econst_int (Int.repr 1) tint)
                                            tint))
                                        (Sset _t'9
                                          (Ecast
                                            (Ebinop Odiv
                                              (Ebinop Omul
                                                (Econst_int (Int.repr 32) tint)
                                                (Econst_int (Int.repr 2) tint)
                                                tint)
                                              (Econst_int (Int.repr 8) tint)
                                              tint) tint))))
                                    (Sifthenelse (Ebinop Ogt
                                                   (Econst_int (Int.repr 1) tint)
                                                   (Ebinop Odiv
                                                     (Ebinop Omul
                                                       (Econst_int (Int.repr 32) tint)
                                                       (Econst_int (Int.repr 2) tint)
                                                       tint)
                                                     (Econst_int (Int.repr 8) tint)
                                                     tint) tint)
                                      (Sset _t'10
                                        (Ecast (Econst_int (Int.repr 1) tint)
                                          tint))
                                      (Sset _t'10
                                        (Ecast
                                          (Ebinop Odiv
                                            (Ebinop Omul
                                              (Econst_int (Int.repr 32) tint)
                                              (Econst_int (Int.repr 2) tint)
                                              tint)
                                            (Econst_int (Int.repr 8) tint)
                                            tint) tint))))
                                  (Sassign
                                    (Efield
                                      (Efield
                                        (Ederef
                                          (Etempvar __g__4 (tptr (Tunion __549 noattr)))
                                          (Tunion __549 noattr)) _words
                                        (Tstruct __547 noattr)) _w1 tuint)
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
                                              (Ecast (Etempvar _t'8 tint)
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
                                                    (Etempvar _t'9 tint)
                                                    tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) (Etempvar _t'10 tint)
                                                tint) tuint)
                                            (Ebinop Osub
                                              (Ebinop Oshl
                                                (Econst_int (Int.repr 1) tint)
                                                (Econst_int (Int.repr 12) tint)
                                                tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint) tuint)
                                          (Econst_int (Int.repr 0) tint)
                                          tuint) tuint) tuint)))))))))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'11
                              (Ederef
                                (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                (tptr (Tunion __549 noattr))))
                            (Sassign
                              (Ederef
                                (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                (tptr (Tunion __549 noattr)))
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
                                (Tstruct __547 noattr)) _w0 tuint)
                            (Ebinop Oor
                              (Ebinop Oor
                                (Ecast
                                  (Ebinop Oshl
                                    (Ebinop Oand
                                      (Ecast (Econst_int (Int.repr 1) tint)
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
                                      (Ecast (Econst_int (Int.repr 4) tint)
                                        tuint)
                                      (Ebinop Osub
                                        (Ebinop Oshl
                                          (Econst_int (Int.repr 1) tint)
                                          (Econst_int (Int.repr 8) tint)
                                          tint)
                                        (Econst_int (Int.repr 1) tint) tint)
                                      tuint) (Econst_int (Int.repr 12) tint)
                                    tuint) tuint) tuint)
                              (Ecast
                                (Ebinop Oshl
                                  (Ebinop Oand
                                    (Ecast
                                      (Ebinop Oadd
                                        (Econst_int (Int.repr 0) tint)
                                        (Econst_int (Int.repr 4) tint) tint)
                                      tuint)
                                    (Ebinop Osub
                                      (Ebinop Oshl
                                        (Econst_int (Int.repr 1) tint)
                                        (Econst_int (Int.repr 7) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tuint) (Econst_int (Int.repr 1) tint)
                                  tuint) tuint) tuint))
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar __g__5 (tptr (Tunion __549 noattr)))
                                  (Tunion __549 noattr)) _words
                                (Tstruct __547 noattr)) _w1 tuint)
                            (Ecast
                              (Ecast
                                (Etempvar _vertices (tptr (Tunion __463 noattr)))
                                tuint) tuint))))
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'12
                              (Ederef
                                (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                (tptr (Tunion __549 noattr))))
                            (Sassign
                              (Ederef
                                (Etempvar _dlist (tptr (tptr (Tunion __549 noattr))))
                                (tptr (Tunion __549 noattr)))
                              (Ebinop Oadd
                                (Etempvar _t'12 (tptr (Tunion __549 noattr)))
                                (Econst_int (Int.repr 1) tint)
                                (tptr (Tunion __549 noattr)))))
                          (Sset __g__6
                            (Ecast
                              (Etempvar _t'12 (tptr (Tunion __549 noattr)))
                              (tptr (Tunion __549 noattr)))))
                        (Ssequence
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar __g__6 (tptr (Tunion __549 noattr)))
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
                                  (Etempvar __g__6 (tptr (Tunion __549 noattr)))
                                  (Tunion __549 noattr)) _words
                                (Tstruct __547 noattr)) _w1 tuint)
                            (Ecast
                              (Evar _dl_draw_quad_verts_0123 (tarray (Tunion __549 noattr) 0))
                              tuint))))))))))
          (Sset _col
            (Ebinop Oadd (Etempvar _col tint) (Econst_int (Int.repr 1) tint)
              tint)))))
    (Sset _row
      (Ebinop Oadd (Etempvar _row tint) (Econst_int (Int.repr 1) tint) tint))))
|}.

Definition f_create_skybox_ortho_matrix := {|
  fn_return := (tptr tvoid);
  fn_callconv := cc_default;
  fn_params := ((_player, tschar) :: nil);
  fn_vars := nil;
  fn_temps := ((_left, tfloat) :: (_right, tfloat) :: (_bottom, tfloat) ::
               (_top, tfloat) :: (_mtx, (tptr (Tunion __472 noattr))) ::
               (_t'1, (tptr tvoid)) :: (_t'5, tint) :: (_t'4, tint) ::
               (_t'3, tint) :: (_t'2, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'5
      (Efield
        (Ederef
          (Ebinop Oadd
            (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
            (Etempvar _player tschar) (tptr (Tstruct _Skybox noattr)))
          (Tstruct _Skybox noattr)) _scaledX tint))
    (Sset _left (Ecast (Etempvar _t'5 tint) tfloat)))
  (Ssequence
    (Ssequence
      (Sset _t'4
        (Efield
          (Ederef
            (Ebinop Oadd
              (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
              (Etempvar _player tschar) (tptr (Tstruct _Skybox noattr)))
            (Tstruct _Skybox noattr)) _scaledX tint))
      (Sset _right
        (Ecast
          (Ebinop Oadd (Etempvar _t'4 tint) (Econst_int (Int.repr 320) tint)
            tint) tfloat)))
    (Ssequence
      (Ssequence
        (Sset _t'3
          (Efield
            (Ederef
              (Ebinop Oadd
                (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
                (Etempvar _player tschar) (tptr (Tstruct _Skybox noattr)))
              (Tstruct _Skybox noattr)) _scaledY tint))
        (Sset _bottom
          (Ecast
            (Ebinop Osub (Etempvar _t'3 tint)
              (Econst_int (Int.repr 240) tint) tint) tfloat)))
      (Ssequence
        (Ssequence
          (Sset _t'2
            (Efield
              (Ederef
                (Ebinop Oadd
                  (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
                  (Etempvar _player tschar) (tptr (Tstruct _Skybox noattr)))
                (Tstruct _Skybox noattr)) _scaledY tint))
          (Sset _top (Ecast (Etempvar _t'2 tint) tfloat)))
        (Ssequence
          (Ssequence
            (Scall (Some _t'1)
              (Evar _alloc_display_list (Tfunction (tuint :: nil)
                                          (tptr tvoid) cc_default))
              ((Esizeof (Tunion __472 noattr) tuint) :: nil))
            (Sset _mtx (Etempvar _t'1 (tptr tvoid))))
          (Ssequence
            (Sifthenelse (Ebinop One
                           (Etempvar _mtx (tptr (Tunion __472 noattr)))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Scall None
                (Evar _guOrtho (Tfunction
                                 ((tptr (Tunion __472 noattr)) :: tfloat ::
                                  tfloat :: tfloat :: tfloat :: tfloat ::
                                  tfloat :: tfloat :: nil) tvoid cc_default))
                ((Etempvar _mtx (tptr (Tunion __472 noattr))) ::
                 (Etempvar _left tfloat) :: (Etempvar _right tfloat) ::
                 (Etempvar _bottom tfloat) :: (Etempvar _top tfloat) ::
                 (Econst_single (Float32.of_bits (Int.repr 0)) tfloat) ::
                 (Econst_single (Float32.of_bits (Int.repr 1077936128)) tfloat) ::
                 (Econst_single (Float32.of_bits (Int.repr 1065353216)) tfloat) ::
                 nil))
              Sskip)
            (Sreturn (Some (Etempvar _mtx (tptr (Tunion __472 noattr)))))))))))
|}.

Definition f_init_skybox_display_list := {|
  fn_return := (tptr (Tunion __549 noattr));
  fn_callconv := cc_default;
  fn_params := ((_player, tschar) :: (_background, tschar) ::
                (_colorIndex, tschar) :: nil);
  fn_vars := ((_dlist, (tptr (Tunion __549 noattr))) :: nil);
  fn_temps := ((_dlCommandCount, tint) :: (_skybox, (tptr tvoid)) ::
               (_ortho, (tptr (Tunion __472 noattr))) ::
               (__g, (tptr (Tunion __549 noattr))) ::
               (__g__1, (tptr (Tunion __549 noattr))) ::
               (__g__2, (tptr (Tunion __549 noattr))) ::
               (__g__3, (tptr (Tunion __549 noattr))) ::
               (__g__4, (tptr (Tunion __549 noattr))) ::
               (_t'6, (tptr (Tunion __549 noattr))) ::
               (_t'5, (tptr (Tunion __549 noattr))) ::
               (_t'4, (tptr (Tunion __549 noattr))) ::
               (_t'3, (tptr (Tunion __549 noattr))) ::
               (_t'2, (tptr tvoid)) :: (_t'1, (tptr tvoid)) ::
               (_t'7, (tptr (Tunion __549 noattr))) :: nil);
  fn_body :=
(Ssequence
  (Sset _dlCommandCount
    (Ebinop Oadd (Econst_int (Int.repr 5) tint)
      (Ebinop Omul
        (Ebinop Omul (Econst_int (Int.repr 3) tint)
          (Econst_int (Int.repr 3) tint) tint) (Econst_int (Int.repr 7) tint)
        tint) tint))
  (Ssequence
    (Ssequence
      (Scall (Some _t'1)
        (Evar _alloc_display_list (Tfunction (tuint :: nil) (tptr tvoid)
                                    cc_default))
        ((Ebinop Omul (Etempvar _dlCommandCount tint)
           (Esizeof (Tunion __549 noattr) tuint) tuint) :: nil))
      (Sset _skybox (Etempvar _t'1 (tptr tvoid))))
    (Ssequence
      (Sassign (Evar _dlist (tptr (Tunion __549 noattr)))
        (Etempvar _skybox (tptr tvoid)))
      (Ssequence
        (Sifthenelse (Ebinop Oeq (Etempvar _skybox (tptr tvoid))
                       (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                       tint)
          (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))))
          (Ssequence
            (Ssequence
              (Scall (Some _t'2)
                (Evar _create_skybox_ortho_matrix (Tfunction (tschar :: nil)
                                                    (tptr tvoid) cc_default))
                ((Etempvar _player tschar) :: nil))
              (Sset _ortho (Etempvar _t'2 (tptr tvoid))))
            (Ssequence
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sset _t'3 (Evar _dlist (tptr (Tunion __549 noattr))))
                    (Sassign (Evar _dlist (tptr (Tunion __549 noattr)))
                      (Ebinop Oadd
                        (Etempvar _t'3 (tptr (Tunion __549 noattr)))
                        (Econst_int (Int.repr 1) tint)
                        (tptr (Tunion __549 noattr)))))
                  (Sset __g
                    (Ecast (Etempvar _t'3 (tptr (Tunion __549 noattr)))
                      (tptr (Tunion __549 noattr)))))
                (Ssequence
                  (Sassign
                    (Efield
                      (Efield
                        (Ederef (Etempvar __g (tptr (Tunion __549 noattr)))
                          (Tunion __549 noattr)) _words
                        (Tstruct __547 noattr)) _w0 tuint)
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
                          (Econst_int (Int.repr 0) tint) tuint) tuint) tuint))
                  (Sassign
                    (Efield
                      (Efield
                        (Ederef (Etempvar __g (tptr (Tunion __549 noattr)))
                          (Tunion __549 noattr)) _words
                        (Tstruct __547 noattr)) _w1 tuint)
                    (Ecast
                      (Evar _dl_skybox_begin (tarray (Tunion __549 noattr) 0))
                      tuint))))
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'4 (Evar _dlist (tptr (Tunion __549 noattr))))
                      (Sassign (Evar _dlist (tptr (Tunion __549 noattr)))
                        (Ebinop Oadd
                          (Etempvar _t'4 (tptr (Tunion __549 noattr)))
                          (Econst_int (Int.repr 1) tint)
                          (tptr (Tunion __549 noattr)))))
                    (Sset __g__1
                      (Ecast (Etempvar _t'4 (tptr (Tunion __549 noattr)))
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
                          (Ebinop Oor
                            (Ecast
                              (Ebinop Oshl
                                (Ebinop Oand
                                  (Ecast (Econst_int (Int.repr 218) tint)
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
                                    (Ebinop Odiv
                                      (Ebinop Osub
                                        (Esizeof (Tunion __472 noattr) tuint)
                                        (Econst_int (Int.repr 1) tint) tuint)
                                      (Econst_int (Int.repr 8) tint) tuint)
                                    tuint)
                                  (Ebinop Osub
                                    (Ebinop Oshl
                                      (Econst_int (Int.repr 1) tint)
                                      (Econst_int (Int.repr 5) tint) tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  tuint) (Econst_int (Int.repr 19) tint)
                                tuint) tuint) tuint)
                          (Ecast
                            (Ebinop Oshl
                              (Ebinop Oand
                                (Ecast
                                  (Ebinop Odiv (Econst_int (Int.repr 0) tint)
                                    (Econst_int (Int.repr 8) tint) tint)
                                  tuint)
                                (Ebinop Osub
                                  (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                    (Econst_int (Int.repr 8) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Econst_int (Int.repr 8) tint) tuint) tuint)
                          tuint)
                        (Ecast
                          (Ebinop Oshl
                            (Ebinop Oand
                              (Ecast
                                (Ebinop Oxor
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Econst_int (Int.repr 4) tint)
                                      (Econst_int (Int.repr 0) tint) tint)
                                    (Econst_int (Int.repr 0) tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint) tuint)
                              (Ebinop Osub
                                (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                                  (Econst_int (Int.repr 8) tint) tint)
                                (Econst_int (Int.repr 1) tint) tint) tuint)
                            (Econst_int (Int.repr 0) tint) tuint) tuint)
                        tuint))
                    (Sassign
                      (Efield
                        (Efield
                          (Ederef
                            (Etempvar __g__1 (tptr (Tunion __549 noattr)))
                            (Tunion __549 noattr)) _words
                          (Tstruct __547 noattr)) _w1 tuint)
                      (Ecast
                        (Ecast (Etempvar _ortho (tptr (Tunion __472 noattr)))
                          tuint) tuint))))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Sset _t'5
                          (Evar _dlist (tptr (Tunion __549 noattr))))
                        (Sassign (Evar _dlist (tptr (Tunion __549 noattr)))
                          (Ebinop Oadd
                            (Etempvar _t'5 (tptr (Tunion __549 noattr)))
                            (Econst_int (Int.repr 1) tint)
                            (tptr (Tunion __549 noattr)))))
                      (Sset __g__2
                        (Ecast (Etempvar _t'5 (tptr (Tunion __549 noattr)))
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
                              (Etempvar __g__2 (tptr (Tunion __549 noattr)))
                              (Tunion __549 noattr)) _words
                            (Tstruct __547 noattr)) _w1 tuint)
                        (Ecast
                          (Evar _dl_skybox_tile_tex_settings (tarray (Tunion __549 noattr) 0))
                          tuint))))
                  (Ssequence
                    (Scall None
                      (Evar _draw_skybox_tile_grid (Tfunction
                                                     ((tptr (tptr (Tunion __549 noattr))) ::
                                                      tschar :: tschar ::
                                                      tschar :: nil) tvoid
                                                     cc_default))
                      ((Eaddrof (Evar _dlist (tptr (Tunion __549 noattr)))
                         (tptr (tptr (Tunion __549 noattr)))) ::
                       (Etempvar _background tschar) ::
                       (Etempvar _player tschar) ::
                       (Etempvar _colorIndex tschar) :: nil))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'6
                              (Evar _dlist (tptr (Tunion __549 noattr))))
                            (Sassign
                              (Evar _dlist (tptr (Tunion __549 noattr)))
                              (Ebinop Oadd
                                (Etempvar _t'6 (tptr (Tunion __549 noattr)))
                                (Econst_int (Int.repr 1) tint)
                                (tptr (Tunion __549 noattr)))))
                          (Sset __g__3
                            (Ecast
                              (Etempvar _t'6 (tptr (Tunion __549 noattr)))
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
                                  (Etempvar __g__3 (tptr (Tunion __549 noattr)))
                                  (Tunion __549 noattr)) _words
                                (Tstruct __547 noattr)) _w1 tuint)
                            (Ecast
                              (Evar _dl_skybox_end (tarray (Tunion __549 noattr) 0))
                              tuint))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'7
                            (Evar _dlist (tptr (Tunion __549 noattr))))
                          (Sset __g__4
                            (Ecast
                              (Etempvar _t'7 (tptr (Tunion __549 noattr)))
                              (tptr (Tunion __549 noattr)))))
                        (Ssequence
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar __g__4 (tptr (Tunion __549 noattr)))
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
                                  (Etempvar __g__4 (tptr (Tunion __549 noattr)))
                                  (Tunion __549 noattr)) _words
                                (Tstruct __547 noattr)) _w1 tuint)
                            (Econst_int (Int.repr 0) tint)))))))))))
        (Sreturn (Some (Etempvar _skybox (tptr tvoid))))))))
|}.

Definition f_create_skybox_facing_camera := {|
  fn_return := (tptr (Tunion __549 noattr));
  fn_callconv := cc_default;
  fn_params := ((_player, tschar) :: (_background, tschar) ::
                (_fov, tfloat) :: (_posX, tfloat) :: (_posY, tfloat) ::
                (_posZ, tfloat) :: (_focX, tfloat) :: (_focY, tfloat) ::
                (_focZ, tfloat) :: nil);
  fn_vars := nil;
  fn_temps := ((_cameraFaceX, tfloat) :: (_cameraFaceY, tfloat) ::
               (_cameraFaceZ, tfloat) :: (_colorIndex, tschar) ::
               (_t'9, (tptr (Tunion __549 noattr))) :: (_t'8, tint) ::
               (_t'7, tint) :: (_t'6, tint) :: (_t'5, tshort) ::
               (_t'4, tfloat) :: (_t'3, tshort) :: (_t'2, tuint) ::
               (_t'1, tint) :: (_t'10, tshort) :: nil);
  fn_body :=
(Ssequence
  (Sset _cameraFaceX
    (Ebinop Osub (Etempvar _focX tfloat) (Etempvar _posX tfloat) tfloat))
  (Ssequence
    (Sset _cameraFaceY
      (Ebinop Osub (Etempvar _focY tfloat) (Etempvar _posY tfloat) tfloat))
    (Ssequence
      (Sset _cameraFaceZ
        (Ebinop Osub (Etempvar _focZ tfloat) (Etempvar _posZ tfloat) tfloat))
      (Ssequence
        (Sset _colorIndex (Ecast (Econst_int (Int.repr 1) tint) tschar))
        (Ssequence
          (Ssequence
            (Sifthenelse (Ebinop Oeq (Etempvar _background tschar)
                           (Econst_int (Int.repr 8) tint) tint)
              (Ssequence
                (Ssequence
                  (Sset _t'10 (Evar _gCurrSaveFileNum tshort))
                  (Scall (Some _t'2)
                    (Evar _save_file_get_star_flags (Tfunction
                                                      (tint :: tint :: nil)
                                                      tuint cc_default))
                    ((Ebinop Osub (Etempvar _t'10 tshort)
                       (Econst_int (Int.repr 1) tint) tint) ::
                     (Ebinop Osub (Econst_int (Int.repr 3) tint)
                       (Econst_int (Int.repr 1) tint) tint) :: nil)))
                (Sset _t'1
                  (Ecast
                    (Eunop Onotbool
                      (Ebinop Oand (Etempvar _t'2 tuint)
                        (Ebinop Oshl (Econst_int (Int.repr 1) tint)
                          (Econst_int (Int.repr 0) tint) tint) tuint) tint)
                    tbool)))
              (Sset _t'1 (Econst_int (Int.repr 0) tint)))
            (Sifthenelse (Etempvar _t'1 tint)
              (Sset _colorIndex
                (Ecast (Econst_int (Int.repr 0) tint) tschar))
              Sskip))
          (Ssequence
            (Sset _fov
              (Econst_single (Float32.of_bits (Int.repr 1119092736)) tfloat))
            (Ssequence
              (Ssequence
                (Scall (Some _t'3)
                  (Evar _atan2s (Tfunction (tfloat :: tfloat :: nil) tshort
                                  cc_default))
                  ((Etempvar _cameraFaceZ tfloat) ::
                   (Etempvar _cameraFaceX tfloat) :: nil))
                (Sassign
                  (Efield
                    (Ederef
                      (Ebinop Oadd
                        (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
                        (Etempvar _player tschar)
                        (tptr (Tstruct _Skybox noattr)))
                      (Tstruct _Skybox noattr)) _yaw tushort)
                  (Etempvar _t'3 tshort)))
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Scall (Some _t'4)
                      (Evar _sqrtf (Tfunction (tfloat :: nil) tfloat
                                     cc_default))
                      ((Ebinop Oadd
                         (Ebinop Omul (Etempvar _cameraFaceX tfloat)
                           (Etempvar _cameraFaceX tfloat) tfloat)
                         (Ebinop Omul (Etempvar _cameraFaceZ tfloat)
                           (Etempvar _cameraFaceZ tfloat) tfloat) tfloat) ::
                       nil))
                    (Scall (Some _t'5)
                      (Evar _atan2s (Tfunction (tfloat :: tfloat :: nil)
                                      tshort cc_default))
                      ((Etempvar _t'4 tfloat) ::
                       (Etempvar _cameraFaceY tfloat) :: nil)))
                  (Sassign
                    (Efield
                      (Ederef
                        (Ebinop Oadd
                          (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
                          (Etempvar _player tschar)
                          (tptr (Tstruct _Skybox noattr)))
                        (Tstruct _Skybox noattr)) _pitch tshort)
                    (Etempvar _t'5 tshort)))
                (Ssequence
                  (Ssequence
                    (Scall (Some _t'6)
                      (Evar _calculate_skybox_scaled_x (Tfunction
                                                         (tschar :: tfloat ::
                                                          nil) tint
                                                         cc_default))
                      ((Etempvar _player tschar) :: (Etempvar _fov tfloat) ::
                       nil))
                    (Sassign
                      (Efield
                        (Ederef
                          (Ebinop Oadd
                            (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
                            (Etempvar _player tschar)
                            (tptr (Tstruct _Skybox noattr)))
                          (Tstruct _Skybox noattr)) _scaledX tint)
                      (Etempvar _t'6 tint)))
                  (Ssequence
                    (Ssequence
                      (Scall (Some _t'7)
                        (Evar _calculate_skybox_scaled_y (Tfunction
                                                           (tschar ::
                                                            tfloat :: nil)
                                                           tint cc_default))
                        ((Etempvar _player tschar) ::
                         (Etempvar _fov tfloat) :: nil))
                      (Sassign
                        (Efield
                          (Ederef
                            (Ebinop Oadd
                              (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
                              (Etempvar _player tschar)
                              (tptr (Tstruct _Skybox noattr)))
                            (Tstruct _Skybox noattr)) _scaledY tint)
                        (Etempvar _t'7 tint)))
                    (Ssequence
                      (Ssequence
                        (Scall (Some _t'8)
                          (Evar _get_top_left_tile_idx (Tfunction
                                                         (tschar :: nil) tint
                                                         cc_default))
                          ((Etempvar _player tschar) :: nil))
                        (Sassign
                          (Efield
                            (Ederef
                              (Ebinop Oadd
                                (Evar _sSkyBoxInfo (tarray (Tstruct _Skybox noattr) 2))
                                (Etempvar _player tschar)
                                (tptr (Tstruct _Skybox noattr)))
                              (Tstruct _Skybox noattr)) _upperLeftTile tint)
                          (Etempvar _t'8 tint)))
                      (Ssequence
                        (Scall (Some _t'9)
                          (Evar _init_skybox_display_list (Tfunction
                                                            (tschar ::
                                                             tschar ::
                                                             tschar :: nil)
                                                            (tptr (Tunion __549 noattr))
                                                            cc_default))
                          ((Etempvar _player tschar) ::
                           (Etempvar _background tschar) ::
                           (Etempvar _colorIndex tschar) :: nil))
                        (Sreturn (Some (Etempvar _t'9 (tptr (Tunion __549 noattr)))))))))))))))))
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
 Composite __472 Union
   (Member_plain _m (tarray (tarray tint 4) 4) ::
    Member_plain _force_structure_alignment tlong :: nil)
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
 Composite _Skybox Struct
   (Member_plain _yaw tushort :: Member_plain _pitch tshort ::
    Member_plain _scaledX tint :: Member_plain _scaledY tint ::
    Member_plain _upperLeftTile tint :: nil)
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
 (_guOrtho,
   Gfun(External (EF_external "guOrtho"
                   (mksignature
                     (AST.Xptr :: AST.Xsingle :: AST.Xsingle ::
                      AST.Xsingle :: AST.Xsingle :: AST.Xsingle ::
                      AST.Xsingle :: AST.Xsingle :: nil) AST.Xvoid
                     cc_default))
     ((tptr (Tunion __472 noattr)) :: tfloat :: tfloat :: tfloat :: tfloat ::
      tfloat :: tfloat :: tfloat :: nil) tvoid cc_default)) ::
 (_segmented_to_virtual,
   Gfun(External (EF_external "segmented_to_virtual"
                   (mksignature (AST.Xptr :: nil) AST.Xptr cc_default))
     ((tptr tvoid) :: nil) (tptr tvoid) cc_default)) ::
 (_alloc_display_list,
   Gfun(External (EF_external "alloc_display_list"
                   (mksignature (AST.Xint :: nil) AST.Xptr cc_default))
     (tuint :: nil) (tptr tvoid) cc_default)) ::
 (_gCurrSaveFileNum, Gvar v_gCurrSaveFileNum) ::
 (_atan2s,
   Gfun(External (EF_external "atan2s"
                   (mksignature (AST.Xsingle :: AST.Xsingle :: nil)
                     AST.Xint16signed cc_default)) (tfloat :: tfloat :: nil)
     tshort cc_default)) ::
 (_make_vertex,
   Gfun(External (EF_external "make_vertex"
                   (mksignature
                     (AST.Xptr :: AST.Xint :: AST.Xint16signed ::
                      AST.Xint16signed :: AST.Xint16signed ::
                      AST.Xint16signed :: AST.Xint16signed ::
                      AST.Xint8unsigned :: AST.Xint8unsigned ::
                      AST.Xint8unsigned :: AST.Xint8unsigned :: nil)
                     AST.Xvoid cc_default))
     ((tptr (Tunion __463 noattr)) :: tint :: tshort :: tshort :: tshort ::
      tshort :: tshort :: tuchar :: tuchar :: tuchar :: tuchar :: nil) tvoid
     cc_default)) ::
 (_round_float,
   Gfun(External (EF_external "round_float"
                   (mksignature (AST.Xsingle :: nil) AST.Xint16signed
                     cc_default)) (tfloat :: nil) tshort cc_default)) ::
 (_save_file_get_star_flags,
   Gfun(External (EF_external "save_file_get_star_flags"
                   (mksignature (AST.Xint :: AST.Xint :: nil) AST.Xint
                     cc_default)) (tint :: tint :: nil) tuint cc_default)) ::
 (_dl_draw_quad_verts_0123, Gvar v_dl_draw_quad_verts_0123) ::
 (_dl_skybox_begin, Gvar v_dl_skybox_begin) ::
 (_dl_skybox_tile_tex_settings, Gvar v_dl_skybox_tile_tex_settings) ::
 (_dl_skybox_end, Gvar v_dl_skybox_end) ::
 (_sSkyBoxInfo, Gvar v_sSkyBoxInfo) ::
 (_bbh_skybox_ptrlist, Gvar v_bbh_skybox_ptrlist) ::
 (_bidw_skybox_ptrlist, Gvar v_bidw_skybox_ptrlist) ::
 (_bitfs_skybox_ptrlist, Gvar v_bitfs_skybox_ptrlist) ::
 (_bits_skybox_ptrlist, Gvar v_bits_skybox_ptrlist) ::
 (_ccm_skybox_ptrlist, Gvar v_ccm_skybox_ptrlist) ::
 (_cloud_floor_skybox_ptrlist, Gvar v_cloud_floor_skybox_ptrlist) ::
 (_clouds_skybox_ptrlist, Gvar v_clouds_skybox_ptrlist) ::
 (_ssl_skybox_ptrlist, Gvar v_ssl_skybox_ptrlist) ::
 (_water_skybox_ptrlist, Gvar v_water_skybox_ptrlist) ::
 (_wdw_skybox_ptrlist, Gvar v_wdw_skybox_ptrlist) ::
 (_sSkyboxTextures, Gvar v_sSkyboxTextures) ::
 (_sSkyboxColors, Gvar v_sSkyboxColors) ::
 (_calculate_skybox_scaled_x, Gfun(Internal f_calculate_skybox_scaled_x)) ::
 (_calculate_skybox_scaled_y, Gfun(Internal f_calculate_skybox_scaled_y)) ::
 (_get_top_left_tile_idx, Gfun(Internal f_get_top_left_tile_idx)) ::
 (_make_skybox_rect, Gfun(Internal f_make_skybox_rect)) ::
 (_draw_skybox_tile_grid, Gfun(Internal f_draw_skybox_tile_grid)) ::
 (_create_skybox_ortho_matrix, Gfun(Internal f_create_skybox_ortho_matrix)) ::
 (_init_skybox_display_list, Gfun(Internal f_init_skybox_display_list)) ::
 (_create_skybox_facing_camera, Gfun(Internal f_create_skybox_facing_camera)) ::
 nil).

Definition public_idents : list ident :=
(_create_skybox_facing_camera :: _init_skybox_display_list ::
 _create_skybox_ortho_matrix :: _draw_skybox_tile_grid ::
 _make_skybox_rect :: _calculate_skybox_scaled_y ::
 _calculate_skybox_scaled_x :: _sSkyboxColors :: _sSkyboxTextures ::
 _wdw_skybox_ptrlist :: _water_skybox_ptrlist :: _ssl_skybox_ptrlist ::
 _clouds_skybox_ptrlist :: _cloud_floor_skybox_ptrlist ::
 _ccm_skybox_ptrlist :: _bits_skybox_ptrlist :: _bitfs_skybox_ptrlist ::
 _bidw_skybox_ptrlist :: _bbh_skybox_ptrlist :: _sSkyBoxInfo ::
 _dl_skybox_end :: _dl_skybox_tile_tex_settings :: _dl_skybox_begin ::
 _dl_draw_quad_verts_0123 :: _save_file_get_star_flags :: _round_float ::
 _make_vertex :: _atan2s :: _gCurrSaveFileNum :: _alloc_display_list ::
 _segmented_to_virtual :: _guOrtho :: _sqrtf :: ___builtin_debug ::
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


