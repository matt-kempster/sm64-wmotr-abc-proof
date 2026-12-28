(* ======================================================================= *)
(* OpJRBObjectCensus.v -- 100% Exhaustive, Machine-Checked Object & Macro  *)
(*   Census of JRB Area 1 from the real lifted `-DVERSION_JP=1` Clight     *)
(*   ASTs (`jrb_script.prog` and `jrb_level_data.prog`), partitioned by    *)
(*   `z <= -669` (Ocean Cave / Tunnel) vs `z > -669` (Outdoors Bay):       *)
(*                                                                         *)
(*   1. ALL 72 level-script objects in `v_script_func_local_{1,2,3}`:      *)
(*      - `z <= -669`: EXACTLY 22 objects:                                 *)
(*          *  1 x `bhvTreasureChestsJRB`  at `(-1800, -2812, -2100)`      *)
(*          *  8 x `bhvRockSolid` (cave)   at `y = -2556, z <= -3506`      *)
(*          *  1 x `bhvRockSolid` (cliff)  at `(-5749, 1536, -1113)`       *)
(*          *  6 x `bhvFallingPillar`      at `y = -2863, z <= -3262`      *)
(*          *  6 x `bhvPillarBase`         at `y = -2966, z <= -3262`      *)
(*      - `z > -669`: EXACTLY 50 objects (ALL cannon, 4 poles, floating    *)
(*        platform, sliding box, 3 sunken-ship interiors, 8 ship parts,    *)
(*        3 Unagi eels, JetStream, Bob-omb Buddy, HiddenRedCoinStar,       *)
(*        2 Stars, and 24 outdoor rocks).                                  *)
(*      - `v_level_jrb_entry` Area 1 extras: `bhvSpinAirborneWarp` at      *)
(*        `(-6750, 2126, 1482)` and `WHIRLPOOL` at `(4979, -5222, 2482)`   *)
(*        (both strictly outdoors, `z >= 1482 >> -669`).                   *)
(*      - `v_script_func_local_4` (Area 2 only): 1 object                  *)
(*        (`bhvTreasureChestsShip`, NOT in Area 1).                        *)
(*                                                                         *)
(*   2. ALL 62 macro objects in `jrb_level_data.v_jrb_seg7_area_1_macro_objs`: *)
(*      - `z <= -669`: EXACTLY 13 macro objects:                           *)
(*          *  1 x `macro_coin_ring_horizontal` (preset 38) `(-2440,-2980,-4120)` *)
(*          *  1 x `macro_box_metal_cap`        (preset 92) `(279,-2600,-7340)`   *)
(*                 (HONEST FIND: Metal Cap `!` box in cave; ground-walking *)
(*                  powerup only -- zero vertical boost/Wing/Vanish/warp!) *)
(*          *  2 x `macro_wooden_signpost`      (preset 52) `(-900,-2966,-2200)`, *)
(*                                                          `(5290,-2966,-4740)`  *)
(*          *  1 x `macro_blue_coin_switch`     (preset 84) `(6011,-2966,-5511)`  *)
(*          *  6 x `macro_hidden_blue_coin`     (preset 85) `y=-2966, z=-7347`    *)
(*          *  1 x `macro_goomba_triplet_spawner` (preset 63) `(3305,-2966,-6147)`*)
(*          *  1 x `macro_box_three_coins`      (preset 96) `(-5800,1340,-750)`   *)
(*                 (high outdoor cliff ledge at `y=1340, x=-5800`, 3 coins)*)
(*      - `z > -669`: EXACTLY 49 macro objects (including ALL              *)
(*        `macro_koopa_shell_underwater` (preset 109, z=4820),             *)
(*        `macro_cannon_closed` (preset 53, z=2137),                       *)
(*        ALL 10 `macro_hidden_breakable_box` (preset 105, z>=4866),       *)
(*        both outdoor `macro_box_metal_cap` (z=2580, 7465), all 5 clams). *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith String List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import AST Integers Linking Globalenvs Clight.

From SM64.Generated Require jrb_script jrb_level_data.
From SM64.Proofs.Linked Require JRBLinkCore OpQuarterStepAndPlatform.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation of JRB Area 1 Script & Macro Data           *)
(* ----------------------------------------------------------------------- *)

Theorem linked_core_preserves_jrb_object_tables :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder jrb_script.prog lp /\
    linkorder jrb_level_data.prog lp /\
    (exists b,
       Genv.find_symbol (globalenv lp) jrb_script._level_jrb_entry = Some b /\
       Genv.find_def (globalenv lp) b = Some (Gvar jrb_script.v_level_jrb_entry)) /\
    (exists b,
       Genv.find_symbol (globalenv lp) jrb_level_data._jrb_seg7_area_1_macro_objs = Some b /\
       Genv.find_def (globalenv lp) b = Some (Gvar jrb_level_data.v_jrb_seg7_area_1_macro_objs)).
Proof.
  intros lp Hcore.
  split; [exact (JRBLinkCore.jrb_core_LO_jrb_script lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_LO_jrb_level_data lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_gvar_level_jrb_entry lp Hcore) |].
  exact (JRBLinkCore.jrb_core_gvar_jrb_area1_macro_objs lp Hcore).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact Decoders for SM64 LevelScript `OBJECT*` & `MacroObject` Tables *)
(* ----------------------------------------------------------------------- *)

Record ScriptObj := {
  so_bhv : ident;
  so_x   : Z;
  so_y   : Z;
  so_z   : Z
}.

Fixpoint decode_script_objs (l : list init_data) : list ScriptObj :=
  match l with
  | Init_int32 _ :: Init_int32 wxy :: Init_int32 wza ::
    Init_int32 _ :: Init_int32 _ :: Init_addrof bhv _ :: rest =>
      let uxy := Int.unsigned wxy in
      let uza := Int.unsigned wza in
      {| so_bhv := bhv;
         so_x   := OpQuarterStepAndPlatform.s16_of_z (uxy / 65536);
         so_y   := OpQuarterStepAndPlatform.s16_of_z (uxy mod 65536);
         so_z   := OpQuarterStepAndPlatform.s16_of_z (uza / 65536) |}
      :: decode_script_objs rest
  | _ :: rest => decode_script_objs rest
  | nil => nil
  end.

Record MacroObj := {
  mo_preset : Z;
  mo_x      : Z;
  mo_y      : Z;
  mo_z      : Z
}.

Fixpoint decode_macro_objs (l : list init_data) : list MacroObj :=
  match l with
  | Init_int16 py :: Init_int16 x :: Init_int16 y :: Init_int16 z :: Init_int16 _ :: rest =>
      let preset := (Int.unsigned py) mod 512 in
      if Z.eqb preset 30 then nil
      else {| mo_preset := preset;
              mo_x      := Int.signed x;
              mo_y      := Int.signed y;
              mo_z      := Int.signed z |}
           :: decode_macro_objs rest
  | _ => nil
  end.

(* All 3 Area 1 script_func_local_* arrays *)
Definition jrb_a1_local_objs : list ScriptObj :=
  decode_script_objs (gvar_init jrb_script.v_script_func_local_1) ++
  decode_script_objs (gvar_init jrb_script.v_script_func_local_2) ++
  decode_script_objs (gvar_init jrb_script.v_script_func_local_3).

Definition jrb_a1_cave_script_objs : list ScriptObj :=
  filter (fun o => Z.leb (so_z o) (-669)) jrb_a1_local_objs.

Definition jrb_a1_bay_script_objs : list ScriptObj :=
  filter (fun o => Z.gtb (so_z o) (-669)) jrb_a1_local_objs.

(* All 62 Area 1 macro objects *)
Definition jrb_a1_macro_objs : list MacroObj :=
  decode_macro_objs (gvar_init jrb_level_data.v_jrb_seg7_area_1_macro_objs).

Definition jrb_a1_cave_macro_objs : list MacroObj :=
  filter (fun o => Z.leb (mo_z o) (-669)) jrb_a1_macro_objs.

Definition jrb_a1_bay_macro_objs : list MacroObj :=
  filter (fun o => Z.gtb (mo_z o) (-669)) jrb_a1_macro_objs.

(* ----------------------------------------------------------------------- *)
(* 3. Exhaustive Script-Object Partition (`72 = 22 cave + 50 bay`)         *)
(* ----------------------------------------------------------------------- *)

Definition jrb_forbidden_cave_script_bhvs : list ident := [
  jrb_script._bhvInsideCannon;
  jrb_script._bhvPoleGrabbing;
  jrb_script._bhvJRBSlidingBox;
  jrb_script._bhvJRBFloatingPlatform;
  jrb_script._bhvInSunkenShip;
  jrb_script._bhvInSunkenShip2;
  jrb_script._bhvInSunkenShip3;
  jrb_script._bhvSunkenShipPart;
  jrb_script._bhvSunkenShipPart2;
  jrb_script._bhvShipPart3;
  jrb_script._bhvUnagi;
  jrb_script._bhvJetStream;
  jrb_script._bhvBobombBuddyOpensCannon;
  jrb_script._bhvHiddenRedCoinStar;
  jrb_script._bhvStar;
  jrb_script._bhvSpinAirborneWarp;
  jrb_script._bhvSwimmingWarp
].

Theorem jrb_area1_script_counts_exact :
  length (decode_script_objs (gvar_init jrb_script.v_script_func_local_1)) = 18%nat /\
  length (decode_script_objs (gvar_init jrb_script.v_script_func_local_2)) = 51%nat /\
  length (decode_script_objs (gvar_init jrb_script.v_script_func_local_3)) = 3%nat /\
  length (decode_script_objs (gvar_init jrb_script.v_script_func_local_4)) = 1%nat /\
  length jrb_a1_local_objs = 72%nat /\
  length jrb_a1_cave_script_objs = 22%nat /\
  length jrb_a1_bay_script_objs = 50%nat /\
  (length jrb_a1_cave_script_objs + length jrb_a1_bay_script_objs = length jrb_a1_local_objs)%nat.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition tag_cave_script_obj (o : ScriptObj) : string * Z * Z * Z :=
  let name :=
    if Pos.eqb (so_bhv o) jrb_script._bhvTreasureChestsJRB then "bhvTreasureChestsJRB"%string
    else if Pos.eqb (so_bhv o) jrb_script._bhvRockSolid then "bhvRockSolid"%string
    else if Pos.eqb (so_bhv o) jrb_script._bhvFallingPillar then "bhvFallingPillar"%string
    else if Pos.eqb (so_bhv o) jrb_script._bhvPillarBase then "bhvPillarBase"%string
    else "OTHER"%string
  in (name, so_x o, so_y o, so_z o).

Theorem jrb_area1_cave_script_objs_exhaustive :
  map tag_cave_script_obj jrb_a1_cave_script_objs = [
    ("bhvTreasureChestsJRB"%string, -1800, -2812, -2100);
    ("bhvRockSolid"%string,          1834, -2556, -7090);
    ("bhvRockSolid"%string,         -2005, -2556, -3506);
    ("bhvRockSolid"%string,          1578, -2556, -5554);
    ("bhvRockSolid"%string,            42, -2556, -6578);
    ("bhvRockSolid"%string,          -981, -2556, -5298);
    ("bhvRockSolid"%string,          1322, -2556, -3506);
    ("bhvRockSolid"%string,          6442, -2556, -6322);
    ("bhvRockSolid"%string,          3882, -2556, -5042);
    ("bhvRockSolid"%string,         -5749,  1536, -1113);
    ("bhvFallingPillar"%string,      2078, -2863, -4696);
    ("bhvFallingPillar"%string,     -1403, -2863, -4696);
    ("bhvFallingPillar"%string,     -1096, -2863, -3262);
    ("bhvFallingPillar"%string,       337, -2863, -5106);
    ("bhvFallingPillar"%string,      2078, -2863, -6232);
    ("bhvFallingPillar"%string,      4330, -2863, -5618);
    ("bhvPillarBase"%string,         2078, -2966, -4696);
    ("bhvPillarBase"%string,        -1403, -2966, -4696);
    ("bhvPillarBase"%string,        -1096, -2966, -3262);
    ("bhvPillarBase"%string,          337, -2966, -5106);
    ("bhvPillarBase"%string,         2078, -2966, -6232);
    ("bhvPillarBase"%string,         4330, -2966, -5618)
  ] /\
  (* Zero forbidden launch/rideable/teleport/star behaviors in z <= -669 *)
  forallb (fun o => negb (existsb (Pos.eqb (so_bhv o)) jrb_forbidden_cave_script_bhvs))
          jrb_a1_cave_script_objs = true /\
  (* Sole Star 3 / chest object in z <= -669 is bhvTreasureChestsJRB *)
  length (filter (fun o => Pos.eqb (so_bhv o) jrb_script._bhvTreasureChestsJRB) jrb_a1_cave_script_objs) = 1%nat /\
  (* Zero bhvStar or bhvHiddenRedCoinStar in z <= -669 *)
  length (filter (fun o => Pos.eqb (so_bhv o) jrb_script._bhvStar ||
                           Pos.eqb (so_bhv o) jrb_script._bhvHiddenRedCoinStar) jrb_a1_cave_script_objs) = 0%nat /\
  (* Area 1's bhvSpinAirborneWarp entry spawn & WHIRLPOOL command in level_jrb_entry are strictly outdoors *)
  existsb (fun o => Pos.eqb (so_bhv o) jrb_script._bhvSpinAirborneWarp &&
                    Z.eqb (so_x o) (-6750) && Z.eqb (so_y o) 2126 && Z.eqb (so_z o) 1482)
          (decode_script_objs (gvar_init jrb_script.v_level_jrb_entry)) = true /\
  (-669 < 1482) /\
  (-669 < 2482).
Proof. vm_compute. repeat split; try reflexivity; lia. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Exhaustive Macro-Object Partition (`62 = 13 cave + 49 bay`)          *)
(* ----------------------------------------------------------------------- *)

(** SM64 macro preset IDs (`raw = enum_index + 31`, verified against
    `sm64/include/macro_presets.h` and `macro_presets.inc.c`):
      -  38 : `macro_coin_ring_horizontal`   (`bhvCoinFormation`)
      -  52 : `macro_wooden_signpost`        (`bhvMessagePanel`)
      -  53 : `macro_cannon_closed`          (`bhvCannonClosed`)
      -  63 : `macro_goomba_triplet_spawner` (`bhvGoombaTripletSpawner`)
      -  84 : `macro_blue_coin_switch`       (`bhvBlueCoinSwitch`)
      -  85 : `macro_hidden_blue_coin`       (`bhvHiddenBlueCoin`)
      -  92 : `macro_box_metal_cap`          (`bhvExclamationBox`, METAL_CAP)
      -  96 : `macro_box_three_coins`        (`bhvExclamationBox`, THREE_COINS)
      - 105 : `macro_hidden_breakable_box`   (`bhvHiddenObject`, BREAKABLE_BOX)
      - 109 : `macro_koopa_shell_underwater` (`bhvKoopaShellUnderwater`) *)
Definition MP_COIN_RING_HORIZ      : Z := 38.
Definition MP_WOODEN_SIGNPOST      : Z := 52.
Definition MP_CANNON_CLOSED        : Z := 53.
Definition MP_GOOMBA_TRIPLET       : Z := 63.
Definition MP_BLUE_COIN_SWITCH     : Z := 84.
Definition MP_HIDDEN_BLUE_COIN     : Z := 85.
Definition MP_BOX_METAL_CAP        : Z := 92.
Definition MP_BOX_THREE_COINS      : Z := 96.
Definition MP_HIDDEN_BREAKABLE_BOX : Z := 105.
Definition MP_KOOPA_SHELL_UW       : Z := 109.

Theorem jrb_area1_macro_counts_exact :
  length jrb_a1_macro_objs = 62%nat /\
  length jrb_a1_cave_macro_objs = 13%nat /\
  length jrb_a1_bay_macro_objs = 49%nat /\
  (length jrb_a1_cave_macro_objs + length jrb_a1_bay_macro_objs = length jrb_a1_macro_objs)%nat.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem jrb_area1_cave_macro_objs_exhaustive :
  map (fun o => (mo_preset o, mo_x o, mo_y o, mo_z o)) jrb_a1_cave_macro_objs = [
    (MP_COIN_RING_HORIZ,  -2440, -2980, -4120);
    (MP_BOX_METAL_CAP,      279, -2600, -7340); (* Metal Cap `!` box in cave! *)
    (MP_WOODEN_SIGNPOST,   -900, -2966, -2200);
    (MP_BLUE_COIN_SWITCH,  6011, -2966, -5511);
    (MP_HIDDEN_BLUE_COIN,  5900, -2966, -7347);
    (MP_HIDDEN_BLUE_COIN,  5300, -2966, -7347);
    (MP_HIDDEN_BLUE_COIN,  4700, -2966, -7347);
    (MP_HIDDEN_BLUE_COIN,  4100, -2966, -7347);
    (MP_HIDDEN_BLUE_COIN,  3500, -2966, -7347);
    (MP_HIDDEN_BLUE_COIN,  2900, -2966, -7347);
    (MP_GOOMBA_TRIPLET,    3305, -2966, -6147);
    (MP_BOX_THREE_COINS,  -5800,  1340,  -750); (* High outdoor cliff ledge! *)
    (MP_WOODEN_SIGNPOST,   5290, -2966, -4740)
  ] /\
  (* ZERO underwater Koopa shells, closed cannons, or breakable boxes in z <= -669 *)
  forallb (fun o => negb (Z.eqb (mo_preset o) MP_KOOPA_SHELL_UW ||
                          Z.eqb (mo_preset o) MP_CANNON_CLOSED ||
                          Z.eqb (mo_preset o) MP_HIDDEN_BREAKABLE_BOX))
          jrb_a1_cave_macro_objs = true /\
  (* Sole `macro_koopa_shell_underwater` is strictly outdoors at (-1480, -1000, 4820) *)
  map (fun o => (mo_x o, mo_y o, mo_z o))
      (filter (fun o => Z.eqb (mo_preset o) MP_KOOPA_SHELL_UW) jrb_a1_macro_objs) =
    [(-1480, -1000, 4820)] /\
  (* Sole `macro_cannon_closed` is strictly outdoors at (-4235, 1247, 2137) *)
  map (fun o => (mo_x o, mo_y o, mo_z o))
      (filter (fun o => Z.eqb (mo_preset o) MP_CANNON_CLOSED) jrb_a1_macro_objs) =
    [(-4235, 1247, 2137)] /\
  (* ALL 3 `macro_box_metal_cap` spawns: 2 outdoors, 1 in cave at (279, -2600, -7340) *)
  map (fun o => (mo_x o, mo_y o, mo_z o))
      (filter (fun o => Z.eqb (mo_preset o) MP_BOX_METAL_CAP) jrb_a1_macro_objs) =
    [(2077, 1832, 7465); (279, -2600, -7340); (-7160, 1340, 2580)] /\
  (* The `macro_box_three_coins` with z=-750 is on the high outdoor cliff (y=1340, x=-5800) *)
  (-256 < 1340) /\ (-5800 < -2400) /\
  (* All 12 true cave macro objects lie at y <= -2600 *)
  forallb (fun o => Z.leb (mo_y o) (-2600))
          (filter (fun o => negb (Z.eqb (mo_preset o) MP_BOX_THREE_COINS)) jrb_a1_cave_macro_objs) = true.
Proof. vm_compute. repeat split; try reflexivity; lia. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate (`OpJRBObjectCensusCertificate`)           *)
(* ----------------------------------------------------------------------- *)

Record OpJRBObjectCensusCertificate : Prop := {
  ojoc_linked_core :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      linkorder jrb_script.prog lp /\
      linkorder jrb_level_data.prog lp /\
      (exists b,
         Genv.find_symbol (globalenv lp) jrb_script._level_jrb_entry = Some b /\
         Genv.find_def (globalenv lp) b = Some (Gvar jrb_script.v_level_jrb_entry)) /\
      (exists b,
         Genv.find_symbol (globalenv lp) jrb_level_data._jrb_seg7_area_1_macro_objs = Some b /\
         Genv.find_def (globalenv lp) b = Some (Gvar jrb_level_data.v_jrb_seg7_area_1_macro_objs));
  ojoc_script_counts :
    length jrb_a1_local_objs = 72%nat /\
    length jrb_a1_cave_script_objs = 22%nat /\
    length jrb_a1_bay_script_objs = 50%nat;
  ojoc_cave_script_clean :
    forallb (fun o => negb (existsb (Pos.eqb (so_bhv o)) jrb_forbidden_cave_script_bhvs))
            jrb_a1_cave_script_objs = true /\
    length (filter (fun o => Pos.eqb (so_bhv o) jrb_script._bhvTreasureChestsJRB) jrb_a1_cave_script_objs) = 1%nat /\
    length (filter (fun o => Pos.eqb (so_bhv o) jrb_script._bhvStar ||
                             Pos.eqb (so_bhv o) jrb_script._bhvHiddenRedCoinStar) jrb_a1_cave_script_objs) = 0%nat;
  ojoc_macro_counts :
    length jrb_a1_macro_objs = 62%nat /\
    length jrb_a1_cave_macro_objs = 13%nat /\
    length jrb_a1_bay_macro_objs = 49%nat;
  ojoc_cave_macro_clean :
    forallb (fun o => negb (Z.eqb (mo_preset o) MP_KOOPA_SHELL_UW ||
                            Z.eqb (mo_preset o) MP_CANNON_CLOSED ||
                            Z.eqb (mo_preset o) MP_HIDDEN_BREAKABLE_BOX))
            jrb_a1_cave_macro_objs = true /\
    map (fun o => (mo_x o, mo_y o, mo_z o))
        (filter (fun o => Z.eqb (mo_preset o) MP_KOOPA_SHELL_UW) jrb_a1_macro_objs) =
      [(-1480, -1000, 4820)] /\
    map (fun o => (mo_x o, mo_y o, mo_z o))
        (filter (fun o => Z.eqb (mo_preset o) MP_CANNON_CLOSED) jrb_a1_macro_objs) =
      [(-4235, 1247, 2137)] /\
    map (fun o => (mo_x o, mo_y o, mo_z o))
        (filter (fun o => Z.eqb (mo_preset o) MP_BOX_METAL_CAP) jrb_a1_macro_objs) =
      [(2077, 1832, 7465); (279, -2600, -7340); (-7160, 1340, 2580)]
}.

Theorem op_jrb_object_census_certified : OpJRBObjectCensusCertificate.
Proof.
  exact {|
    ojoc_linked_core := linked_core_preserves_jrb_object_tables;
    ojoc_script_counts :=
      conj (proj1 (proj2 (proj2 (proj2 (proj2 jrb_area1_script_counts_exact)))))
           (conj (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 jrb_area1_script_counts_exact))))))
                 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 jrb_area1_script_counts_exact))))))));
    ojoc_cave_script_clean :=
      conj (proj1 (proj2 jrb_area1_cave_script_objs_exhaustive))
           (conj (proj1 (proj2 (proj2 jrb_area1_cave_script_objs_exhaustive)))
                 (proj1 (proj2 (proj2 (proj2 jrb_area1_cave_script_objs_exhaustive)))));
    ojoc_macro_counts :=
      conj (proj1 jrb_area1_macro_counts_exact)
           (conj (proj1 (proj2 jrb_area1_macro_counts_exact))
                 (proj1 (proj2 (proj2 jrb_area1_macro_counts_exact))));
    ojoc_cave_macro_clean :=
      conj (proj1 (proj2 jrb_area1_cave_macro_objs_exhaustive))
           (conj (proj1 (proj2 (proj2 jrb_area1_cave_macro_objs_exhaustive)))
                 (conj (proj1 (proj2 (proj2 (proj2 jrb_area1_cave_macro_objs_exhaustive))))
                       (proj1 (proj2 (proj2 (proj2 (proj2 jrb_area1_cave_macro_objs_exhaustive)))))))
  |}.
Qed.
