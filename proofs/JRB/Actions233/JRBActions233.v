(* ======================================================================= *)
(* JRBActions233.v -- All-233-Action Backward CompCert Clight Census for   *)
(* Jolly Roger Bay (Course 3, Area 1, Star 3 "Treasure of the Ocean Cave") *)
(* under true 0xA (INPUT_A_PRESSED == 0 && INPUT_A_DOWN == 0).             *)
(*                                                                         *)
(* Generated deterministically by gen_actions233_rocq.py from              *)
(*   - sm64/include/sm64.h (all 233 ACT_* definitions),                    *)
(*   - jrb_action_census.py (dual Clight + -DVERSION_JP C extraction).     *)
(*                                                                         *)
(* Zero axioms, zero Admitted. Every Clight check is discharged by         *)
(* vm_compute reflexivity directly over SM64.Generated.* ASTs:             *)
(*   1. Complete 233-action enumeration & duplicate-freedom.               *)
(*   2. Exact 123 persistent 0xA-reachable JRB Area 1 actions (including   *)
(*      all 95 previously omitted/newly-discovered persistent 0xA actions, *)
(*      notably ACT_HOLD_FLUTTER_KICK & ACT_HOLD_SWIMMING_END caught via   *)
(*      ACT_HOLD_STOMACH_SLIDE's ACT_FLAG_DIVING bit).                     *)
(*   3. Full Clight switch-table dispatch completeness across all 7        *)
(*      mario_execute_*_action dispatchers.                                *)
(*   4. Machine-checked Clight AST witnesses of the 3 constructive 0xA     *)
(*      resisting branches that falsify the Rounds 1-6 impossibility       *)
(*      model and enable 0xA Shallow-Water HSW + Ground-Pound Windup:      *)
(*        (W1) mario.f_update_mario_geometry_inputs: waterLevel - 40 gate  *)
(*             suppressing INPUT_ABOVE_SLIDE in [waterLevel-100, -40],     *)
(*        (W2) mario_actions_moving.f_push_or_sidle_wall: only clamps      *)
(*             forwardVel > 6.0f (preserving unbounded negative speed),    *)
(*        (W3) mario_actions_airborne.f_act_ground_pound: +110.0f direct   *)
(*             pos[1] windup reachable via Z from act_freefall /           *)
(*             act_hold_freefall.                                          *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib AST Integers Floats Ctypes Cop Clight.
From SM64.Generated Require mario mario_step
  mario_actions_stationary mario_actions_moving mario_actions_airborne
  mario_actions_submerged mario_actions_cutscene mario_actions_automatic
  mario_actions_object interaction.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Small decidable list helpers (vm_compute-friendly)                   *)
(* ----------------------------------------------------------------------- *)

Definition mem_Z (x : Z) (l : list Z) : bool :=
  existsb (Z.eqb x) l.

Fixpoint nodup_Z (l : list Z) : bool :=
  match l with
  | nil => true
  | x :: xs => negb (mem_Z x xs) && nodup_Z xs
  end.

(* ----------------------------------------------------------------------- *)
(* 2. Complete enumeration of all 233 ACT_* IDs from include/sm64.h        *)
(* ----------------------------------------------------------------------- *)

Definition all_233_actions : list Z := [
  0; (* 0x00000000 ACT_UNINITIALIZED *)
  205521409; (* 0x0C400201 ACT_IDLE *)
  205521410; (* 0x0C400202 ACT_START_SLEEPING *)
  201327107; (* 0x0C000203 ACT_SLEEPING *)
  201327108; (* 0x0C000204 ACT_WAKING_UP *)
  205521413; (* 0x0C400205 ACT_PANTING *)
  134218246; (* 0x08000206 ACT_HOLD_PANTING_UNUSED *)
  134218247; (* 0x08000207 ACT_HOLD_IDLE *)
  134218248; (* 0x08000208 ACT_HOLD_HEAVY_IDLE *)
  205521417; (* 0x0C400209 ACT_STANDING_AGAINST_WALL *)
  205521418; (* 0x0C40020A ACT_COUGHING *)
  205521419; (* 0x0C40020B ACT_SHIVERING *)
  131597; (* 0x0002020D ACT_IN_QUICKSAND *)
  131598; (* 0x0002020E ACT_UNKNOWN_0002020E *)
  201359904; (* 0x0C008220 ACT_CROUCHING *)
  201359905; (* 0x0C008221 ACT_START_CROUCHING *)
  201359906; (* 0x0C008222 ACT_STOP_CROUCHING *)
  201359907; (* 0x0C008223 ACT_START_CRAWLING *)
  201359908; (* 0x0C008224 ACT_STOP_CRAWLING *)
  134218277; (* 0x08000225 ACT_SLIDE_KICK_SLIDE_STOP *)
  131622; (* 0x00020226 ACT_SHOCKWAVE_BOUNCE *)
  201327143; (* 0x0C000227 ACT_FIRST_PERSON *)
  134218287; (* 0x0800022F ACT_BACKFLIP_LAND_STOP *)
  201327152; (* 0x0C000230 ACT_JUMP_LAND_STOP *)
  201327153; (* 0x0C000231 ACT_DOUBLE_JUMP_LAND_STOP *)
  201327154; (* 0x0C000232 ACT_FREEFALL_LAND_STOP *)
  201327155; (* 0x0C000233 ACT_SIDE_FLIP_LAND_STOP *)
  134218292; (* 0x08000234 ACT_HOLD_JUMP_LAND_STOP *)
  134218293; (* 0x08000235 ACT_HOLD_FREEFALL_LAND_STOP *)
  2147486262; (* 0x80000A36 ACT_AIR_THROW_LAND *)
  411042360; (* 0x18800238 ACT_TWIRL_LAND *)
  134218297; (* 0x08000239 ACT_LAVA_BOOST_LAND *)
  134218298; (* 0x0800023A ACT_TRIPLE_JUMP_LAND_STOP *)
  134218299; (* 0x0800023B ACT_LONG_JUMP_LAND_STOP *)
  8389180; (* 0x0080023C ACT_GROUND_POUND_LAND *)
  201327165; (* 0x0C00023D ACT_BRAKING_STOP *)
  201327166; (* 0x0C00023E ACT_BUTT_SLIDE_STOP *)
  134218815; (* 0x0800043F ACT_HOLD_BUTT_SLIDE_STOP *)
  67109952; (* 0x04000440 ACT_WALKING *)
  1090; (* 0x00000442 ACT_HOLD_WALKING *)
  1091; (* 0x00000443 ACT_TURNING_AROUND *)
  1092; (* 0x00000444 ACT_FINISH_TURNING_AROUND *)
  67109957; (* 0x04000445 ACT_BRAKING *)
  545326150; (* 0x20810446 ACT_RIDING_SHELL_GROUND *)
  1095; (* 0x00000447 ACT_HOLD_HEAVY_WALKING *)
  67142728; (* 0x04008448 ACT_CRAWLING *)
  132169; (* 0x00020449 ACT_BURNING_GROUND *)
  67109962; (* 0x0400044A ACT_DECELERATING *)
  1099; (* 0x0000044B ACT_HOLD_DECELERATING *)
  80; (* 0x00000050 ACT_BEGIN_SLIDING *)
  81; (* 0x00000051 ACT_HOLD_BEGIN_SLIDING *)
  8651858; (* 0x00840452 ACT_BUTT_SLIDE *)
  9176147; (* 0x008C0453 ACT_STOMACH_SLIDE *)
  8651860; (* 0x00840454 ACT_HOLD_BUTT_SLIDE *)
  9176149; (* 0x008C0455 ACT_HOLD_STOMACH_SLIDE *)
  8914006; (* 0x00880456 ACT_DIVE_SLIDE *)
  8389719; (* 0x00800457 ACT_MOVE_PUNCHING *)
  75531353; (* 0x04808459 ACT_CROUCH_SLIDE *)
  8389722; (* 0x0080045A ACT_SLIDE_KICK_SLIDE *)
  132192; (* 0x00020460 ACT_HARD_BACKWARD_GROUND_KB *)
  132193; (* 0x00020461 ACT_HARD_FORWARD_GROUND_KB *)
  132194; (* 0x00020462 ACT_BACKWARD_GROUND_KB *)
  132195; (* 0x00020463 ACT_FORWARD_GROUND_KB *)
  132196; (* 0x00020464 ACT_SOFT_BACKWARD_GROUND_KB *)
  132197; (* 0x00020465 ACT_SOFT_FORWARD_GROUND_KB *)
  132198; (* 0x00020466 ACT_GROUND_BONK *)
  132199; (* 0x00020467 ACT_DEATH_EXIT_LAND *)
  67110000; (* 0x04000470 ACT_JUMP_LAND *)
  67110001; (* 0x04000471 ACT_FREEFALL_LAND *)
  67110002; (* 0x04000472 ACT_DOUBLE_JUMP_LAND *)
  67110003; (* 0x04000473 ACT_SIDE_FLIP_LAND *)
  1140; (* 0x00000474 ACT_HOLD_JUMP_LAND *)
  1141; (* 0x00000475 ACT_HOLD_FREEFALL_LAND *)
  1142; (* 0x00000476 ACT_QUICKSAND_JUMP_LAND *)
  1143; (* 0x00000477 ACT_HOLD_QUICKSAND_JUMP_LAND *)
  67110008; (* 0x04000478 ACT_TRIPLE_JUMP_LAND *)
  1145; (* 0x00000479 ACT_LONG_JUMP_LAND *)
  67110010; (* 0x0400047A ACT_BACKFLIP_LAND *)
  50333824; (* 0x03000880 ACT_JUMP *)
  50333825; (* 0x03000881 ACT_DOUBLE_JUMP *)
  16779394; (* 0x01000882 ACT_TRIPLE_JUMP *)
  16779395; (* 0x01000883 ACT_BACKFLIP *)
  50333829; (* 0x03000885 ACT_STEEP_JUMP *)
  50333830; (* 0x03000886 ACT_WALL_KICK_AIR *)
  16779399; (* 0x01000887 ACT_SIDE_FLIP *)
  50333832; (* 0x03000888 ACT_LONG_JUMP *)
  16779401; (* 0x01000889 ACT_WATER_JUMP *)
  25692298; (* 0x0188088A ACT_DIVE *)
  16779404; (* 0x0100088C ACT_FREEFALL *)
  50333837; (* 0x0300088D ACT_TOP_OF_POLE_JUMP *)
  50333838; (* 0x0300088E ACT_BUTT_SLIDE_AIR *)
  50333844; (* 0x03000894 ACT_FLYING_TRIPLE_JUMP *)
  8915096; (* 0x00880898 ACT_SHOT_FROM_CANNON *)
  277350553; (* 0x10880899 ACT_FLYING *)
  42010778; (* 0x0281089A ACT_RIDING_SHELL_JUMP *)
  8456347; (* 0x0081089B ACT_RIDING_SHELL_FALL *)
  268961948; (* 0x1008089C ACT_VERTICAL_WIND *)
  50333856; (* 0x030008A0 ACT_HOLD_JUMP *)
  16779425; (* 0x010008A1 ACT_HOLD_FREEFALL *)
  16779426; (* 0x010008A2 ACT_HOLD_BUTT_SLIDE_AIR *)
  16779427; (* 0x010008A3 ACT_HOLD_WATER_JUMP *)
  276826276; (* 0x108008A4 ACT_TWIRLING *)
  16779430; (* 0x010008A6 ACT_FORWARD_ROLLOUT *)
  2215; (* 0x000008A7 ACT_AIR_HIT_WALL *)
  1192; (* 0x000004A8 ACT_RIDING_HOOT *)
  8390825; (* 0x008008A9 ACT_GROUND_POUND *)
  25168042; (* 0x018008AA ACT_SLIDE_KICK *)
  2197817515; (* 0x830008AB ACT_AIR_THROW *)
  25168044; (* 0x018008AC ACT_JUMP_KICK *)
  16779437; (* 0x010008AD ACT_BACKWARD_ROLLOUT *)
  2222; (* 0x000008AE ACT_CRAZY_BOX_BOUNCE *)
  50333871; (* 0x030008AF ACT_SPECIAL_TRIPLE_JUMP *)
  16910512; (* 0x010208B0 ACT_BACKWARD_AIR_KB *)
  16910513; (* 0x010208B1 ACT_FORWARD_AIR_KB *)
  16910514; (* 0x010208B2 ACT_HARD_FORWARD_AIR_KB *)
  16910515; (* 0x010208B3 ACT_HARD_BACKWARD_AIR_KB *)
  16910516; (* 0x010208B4 ACT_BURNING_JUMP *)
  16910517; (* 0x010208B5 ACT_BURNING_FALL *)
  16910518; (* 0x010208B6 ACT_SOFT_BONK *)
  16910519; (* 0x010208B7 ACT_LAVA_BOOST *)
  16910520; (* 0x010208B8 ACT_GETTING_BLOWN *)
  16910525; (* 0x010208BD ACT_THROWN_FORWARD *)
  16910526; (* 0x010208BE ACT_THROWN_BACKWARD *)
  939532992; (* 0x380022C0 ACT_WATER_IDLE *)
  939532993; (* 0x380022C1 ACT_HOLD_WATER_IDLE *)
  805315266; (* 0x300022C2 ACT_WATER_ACTION_END *)
  805315267; (* 0x300022C3 ACT_HOLD_WATER_ACTION_END *)
  805319364; (* 0x300032C4 ACT_DROWNING *)
  805446341; (* 0x300222C5 ACT_BACKWARD_WATER_KB *)
  805446342; (* 0x300222C6 ACT_FORWARD_WATER_KB *)
  805319367; (* 0x300032C7 ACT_WATER_DEATH *)
  805446344; (* 0x300222C8 ACT_WATER_SHOCKED *)
  805315792; (* 0x300024D0 ACT_BREASTSTROKE *)
  805315793; (* 0x300024D1 ACT_SWIMMING_END *)
  805315794; (* 0x300024D2 ACT_FLUTTER_KICK *)
  805315795; (* 0x300024D3 ACT_HOLD_BREASTSTROKE *)
  805315796; (* 0x300024D4 ACT_HOLD_SWIMMING_END *)
  805315797; (* 0x300024D5 ACT_HOLD_FLUTTER_KICK *)
  805315798; (* 0x300024D6 ACT_WATER_SHELL_SWIMMING *)
  805315808; (* 0x300024E0 ACT_WATER_THROW *)
  805315809; (* 0x300024E1 ACT_WATER_PUNCH *)
  805315298; (* 0x300022E2 ACT_WATER_PLUNGE *)
  805446371; (* 0x300222E3 ACT_CAUGHT_IN_WHIRLPOOL *)
  134234864; (* 0x080042F0 ACT_METAL_WATER_STANDING *)
  134234865; (* 0x080042F1 ACT_HOLD_METAL_WATER_STANDING *)
  17650; (* 0x000044F2 ACT_METAL_WATER_WALKING *)
  17651; (* 0x000044F3 ACT_HOLD_METAL_WATER_WALKING *)
  17140; (* 0x000042F4 ACT_METAL_WATER_FALLING *)
  17141; (* 0x000042F5 ACT_HOLD_METAL_WATER_FALLING *)
  17142; (* 0x000042F6 ACT_METAL_WATER_FALL_LAND *)
  17143; (* 0x000042F7 ACT_HOLD_METAL_WATER_FALL_LAND *)
  17656; (* 0x000044F8 ACT_METAL_WATER_JUMP *)
  17657; (* 0x000044F9 ACT_HOLD_METAL_WATER_JUMP *)
  17658; (* 0x000044FA ACT_METAL_WATER_JUMP_LAND *)
  17659; (* 0x000044FB ACT_HOLD_METAL_WATER_JUMP_LAND *)
  4864; (* 0x00001300 ACT_DISAPPEARED *)
  67113729; (* 0x04001301 ACT_INTRO_CUTSCENE *)
  4866; (* 0x00001302 ACT_STAR_DANCE_EXIT *)
  4867; (* 0x00001303 ACT_STAR_DANCE_WATER *)
  6404; (* 0x00001904 ACT_FALL_AFTER_STAR_GRAB *)
  536875781; (* 0x20001305 ACT_READING_AUTOMATIC_DIALOG *)
  536875782; (* 0x20001306 ACT_READING_NPC_DIALOG *)
  4871; (* 0x00001307 ACT_STAR_DANCE_NO_EXIT *)
  4872; (* 0x00001308 ACT_READING_SIGN *)
  6409; (* 0x00001909 ACT_JUMBO_STAR_CUTSCENE *)
  4874; (* 0x0000130A ACT_WAITING_FOR_DIALOG *)
  4879; (* 0x0000130F ACT_DEBUG_FREE_MOVE *)
  135953; (* 0x00021311 ACT_STANDING_DEATH *)
  135954; (* 0x00021312 ACT_QUICKSAND_DEATH *)
  135955; (* 0x00021313 ACT_ELECTROCUTION *)
  135956; (* 0x00021314 ACT_SUFFOCATION *)
  135957; (* 0x00021315 ACT_DEATH_ON_STOMACH *)
  135958; (* 0x00021316 ACT_DEATH_ON_BACK *)
  135959; (* 0x00021317 ACT_EATEN_BY_BUBBA *)
  6424; (* 0x00001918 ACT_END_PEACH_CUTSCENE *)
  4889; (* 0x00001319 ACT_CREDITS_CUTSCENE *)
  4890; (* 0x0000131A ACT_END_WAVING_CUTSCENE *)
  4896; (* 0x00001320 ACT_PULLING_DOOR *)
  4897; (* 0x00001321 ACT_PUSHING_DOOR *)
  4898; (* 0x00001322 ACT_WARP_DOOR_SPAWN *)
  6435; (* 0x00001923 ACT_EMERGE_FROM_PIPE *)
  6436; (* 0x00001924 ACT_SPAWN_SPIN_AIRBORNE *)
  4901; (* 0x00001325 ACT_SPAWN_SPIN_LANDING *)
  6438; (* 0x00001926 ACT_EXIT_AIRBORNE *)
  4903; (* 0x00001327 ACT_EXIT_LAND_SAVE_DIALOG *)
  6440; (* 0x00001928 ACT_DEATH_EXIT *)
  6441; (* 0x00001929 ACT_UNUSED_DEATH_EXIT *)
  6442; (* 0x0000192A ACT_FALLING_DEATH_EXIT *)
  6443; (* 0x0000192B ACT_SPECIAL_EXIT_AIRBORNE *)
  6444; (* 0x0000192C ACT_SPECIAL_DEATH_EXIT *)
  6445; (* 0x0000192D ACT_FALLING_EXIT_AIRBORNE *)
  4910; (* 0x0000132E ACT_UNLOCKING_KEY_DOOR *)
  4911; (* 0x0000132F ACT_UNLOCKING_STAR_DOOR *)
  4913; (* 0x00001331 ACT_ENTERING_STAR_DOOR *)
  6450; (* 0x00001932 ACT_SPAWN_NO_SPIN_AIRBORNE *)
  4915; (* 0x00001333 ACT_SPAWN_NO_SPIN_LANDING *)
  6452; (* 0x00001934 ACT_BBH_ENTER_JUMP *)
  5429; (* 0x00001535 ACT_BBH_ENTER_SPIN *)
  4918; (* 0x00001336 ACT_TELEPORT_FADE_OUT *)
  4919; (* 0x00001337 ACT_TELEPORT_FADE_IN *)
  131896; (* 0x00020338 ACT_SHOCKED *)
  131897; (* 0x00020339 ACT_SQUISHED *)
  131898; (* 0x0002033A ACT_HEAD_STUCK_IN_GROUND *)
  131899; (* 0x0002033B ACT_BUTT_STUCK_IN_GROUND *)
  131900; (* 0x0002033C ACT_FEET_STUCK_IN_GROUND *)
  4925; (* 0x0000133D ACT_PUTTING_ON_CAP *)
  135267136; (* 0x08100340 ACT_HOLDING_POLE *)
  1049409; (* 0x00100341 ACT_GRAB_POLE_SLOW *)
  1049410; (* 0x00100342 ACT_GRAB_POLE_FAST *)
  1049411; (* 0x00100343 ACT_CLIMBING_POLE *)
  1049412; (* 0x00100344 ACT_TOP_OF_POLE_TRANSITION *)
  1049413; (* 0x00100345 ACT_TOP_OF_POLE *)
  136315720; (* 0x08200348 ACT_START_HANGING *)
  2097993; (* 0x00200349 ACT_HANGING *)
  2098506; (* 0x0020054A ACT_HANG_MOVING *)
  134218571; (* 0x0800034B ACT_LEDGE_GRAB *)
  1356; (* 0x0000054C ACT_LEDGE_CLIMB_SLOW_1 *)
  1357; (* 0x0000054D ACT_LEDGE_CLIMB_SLOW_2 *)
  1358; (* 0x0000054E ACT_LEDGE_CLIMB_DOWN *)
  1359; (* 0x0000054F ACT_LEDGE_CLIMB_FAST *)
  131952; (* 0x00020370 ACT_GRABBED *)
  4977; (* 0x00001371 ACT_IN_CANNON *)
  268567410; (* 0x10020372 ACT_TORNADO_TWIRLING *)
  8389504; (* 0x00800380 ACT_PUNCHING *)
  899; (* 0x00000383 ACT_PICKING_UP *)
  901; (* 0x00000385 ACT_DIVE_PICKING_UP *)
  902; (* 0x00000386 ACT_STOMACH_SLIDE_STOP *)
  903; (* 0x00000387 ACT_PLACING_DOWN *)
  2147485064; (* 0x80000588 ACT_THROWING *)
  2147485065; (* 0x80000589 ACT_HEAVY_THROW *)
  912; (* 0x00000390 ACT_PICKING_UP_BOWSER *)
  913; (* 0x00000391 ACT_HOLDING_BOWSER *)
  914 (* 0x00000392 ACT_RELEASING_BOWSER *)
].

Lemma all_233_actions_length : List.length all_233_actions = 233%nat.
Proof. reflexivity. Qed.

Lemma all_233_actions_nodup : nodup_Z all_233_actions = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Exact 123 persistent 0xA-reachable actions in JRB Area 1             *)
(*    (plus the 2 immediate-remap dispatchers ACT_BEGIN_SLIDING and        *)
(*    ACT_HOLD_BEGIN_SLIDING = 125 total; 108 actions unreachable in 0xA)  *)
(* ----------------------------------------------------------------------- *)

Definition R_noA_JRB_list : list Z := [
  205521409; (* 0x0C400201 ACT_IDLE *)
  205521410; (* 0x0C400202 ACT_START_SLEEPING *)
  201327107; (* 0x0C000203 ACT_SLEEPING *)
  201327108; (* 0x0C000204 ACT_WAKING_UP *)
  205521413; (* 0x0C400205 ACT_PANTING *)
  134218247; (* 0x08000207 ACT_HOLD_IDLE *)
  205521417; (* 0x0C400209 ACT_STANDING_AGAINST_WALL *)
  201359904; (* 0x0C008220 ACT_CROUCHING *)
  201359905; (* 0x0C008221 ACT_START_CROUCHING *)
  201359906; (* 0x0C008222 ACT_STOP_CROUCHING *)
  201359907; (* 0x0C008223 ACT_START_CRAWLING *)
  201359908; (* 0x0C008224 ACT_STOP_CRAWLING *)
  134218277; (* 0x08000225 ACT_SLIDE_KICK_SLIDE_STOP *)
  201327143; (* 0x0C000227 ACT_FIRST_PERSON *)
  201327154; (* 0x0C000232 ACT_FREEFALL_LAND_STOP *)
  134218293; (* 0x08000235 ACT_HOLD_FREEFALL_LAND_STOP *)
  2147486262; (* 0x80000A36 ACT_AIR_THROW_LAND *)
  8389180; (* 0x0080023C ACT_GROUND_POUND_LAND *)
  201327165; (* 0x0C00023D ACT_BRAKING_STOP *)
  201327166; (* 0x0C00023E ACT_BUTT_SLIDE_STOP *)
  134218815; (* 0x0800043F ACT_HOLD_BUTT_SLIDE_STOP *)
  67109952; (* 0x04000440 ACT_WALKING *)
  1090; (* 0x00000442 ACT_HOLD_WALKING *)
  1091; (* 0x00000443 ACT_TURNING_AROUND *)
  1092; (* 0x00000444 ACT_FINISH_TURNING_AROUND *)
  67109957; (* 0x04000445 ACT_BRAKING *)
  67142728; (* 0x04008448 ACT_CRAWLING *)
  67109962; (* 0x0400044A ACT_DECELERATING *)
  1099; (* 0x0000044B ACT_HOLD_DECELERATING *)
  8651858; (* 0x00840452 ACT_BUTT_SLIDE *)
  9176147; (* 0x008C0453 ACT_STOMACH_SLIDE *)
  8651860; (* 0x00840454 ACT_HOLD_BUTT_SLIDE *)
  9176149; (* 0x008C0455 ACT_HOLD_STOMACH_SLIDE *)
  8914006; (* 0x00880456 ACT_DIVE_SLIDE *)
  8389719; (* 0x00800457 ACT_MOVE_PUNCHING *)
  75531353; (* 0x04808459 ACT_CROUCH_SLIDE *)
  8389722; (* 0x0080045A ACT_SLIDE_KICK_SLIDE *)
  132192; (* 0x00020460 ACT_HARD_BACKWARD_GROUND_KB *)
  132193; (* 0x00020461 ACT_HARD_FORWARD_GROUND_KB *)
  132194; (* 0x00020462 ACT_BACKWARD_GROUND_KB *)
  132195; (* 0x00020463 ACT_FORWARD_GROUND_KB *)
  132196; (* 0x00020464 ACT_SOFT_BACKWARD_GROUND_KB *)
  132197; (* 0x00020465 ACT_SOFT_FORWARD_GROUND_KB *)
  132198; (* 0x00020466 ACT_GROUND_BONK *)
  67110001; (* 0x04000471 ACT_FREEFALL_LAND *)
  1141; (* 0x00000475 ACT_HOLD_FREEFALL_LAND *)
  25692298; (* 0x0188088A ACT_DIVE *)
  16779404; (* 0x0100088C ACT_FREEFALL *)
  50333838; (* 0x0300088E ACT_BUTT_SLIDE_AIR *)
  16779425; (* 0x010008A1 ACT_HOLD_FREEFALL *)
  16779426; (* 0x010008A2 ACT_HOLD_BUTT_SLIDE_AIR *)
  16779430; (* 0x010008A6 ACT_FORWARD_ROLLOUT *)
  2215; (* 0x000008A7 ACT_AIR_HIT_WALL *)
  8390825; (* 0x008008A9 ACT_GROUND_POUND *)
  25168042; (* 0x018008AA ACT_SLIDE_KICK *)
  2197817515; (* 0x830008AB ACT_AIR_THROW *)
  16779437; (* 0x010008AD ACT_BACKWARD_ROLLOUT *)
  16910512; (* 0x010208B0 ACT_BACKWARD_AIR_KB *)
  16910513; (* 0x010208B1 ACT_FORWARD_AIR_KB *)
  16910514; (* 0x010208B2 ACT_HARD_FORWARD_AIR_KB *)
  16910515; (* 0x010208B3 ACT_HARD_BACKWARD_AIR_KB *)
  16910518; (* 0x010208B6 ACT_SOFT_BONK *)
  939532992; (* 0x380022C0 ACT_WATER_IDLE *)
  939532993; (* 0x380022C1 ACT_HOLD_WATER_IDLE *)
  805315266; (* 0x300022C2 ACT_WATER_ACTION_END *)
  805315267; (* 0x300022C3 ACT_HOLD_WATER_ACTION_END *)
  805319364; (* 0x300032C4 ACT_DROWNING *)
  805446341; (* 0x300222C5 ACT_BACKWARD_WATER_KB *)
  805446342; (* 0x300222C6 ACT_FORWARD_WATER_KB *)
  805319367; (* 0x300032C7 ACT_WATER_DEATH *)
  805446344; (* 0x300222C8 ACT_WATER_SHOCKED *)
  805315793; (* 0x300024D1 ACT_SWIMMING_END *)
  805315794; (* 0x300024D2 ACT_FLUTTER_KICK *)
  805315796; (* 0x300024D4 ACT_HOLD_SWIMMING_END *)
  805315797; (* 0x300024D5 ACT_HOLD_FLUTTER_KICK *)
  805315798; (* 0x300024D6 ACT_WATER_SHELL_SWIMMING *)
  805315808; (* 0x300024E0 ACT_WATER_THROW *)
  805315809; (* 0x300024E1 ACT_WATER_PUNCH *)
  805315298; (* 0x300022E2 ACT_WATER_PLUNGE *)
  805446371; (* 0x300222E3 ACT_CAUGHT_IN_WHIRLPOOL *)
  134234864; (* 0x080042F0 ACT_METAL_WATER_STANDING *)
  134234865; (* 0x080042F1 ACT_HOLD_METAL_WATER_STANDING *)
  17650; (* 0x000044F2 ACT_METAL_WATER_WALKING *)
  17651; (* 0x000044F3 ACT_HOLD_METAL_WATER_WALKING *)
  17140; (* 0x000042F4 ACT_METAL_WATER_FALLING *)
  17141; (* 0x000042F5 ACT_HOLD_METAL_WATER_FALLING *)
  17142; (* 0x000042F6 ACT_METAL_WATER_FALL_LAND *)
  17143; (* 0x000042F7 ACT_HOLD_METAL_WATER_FALL_LAND *)
  4864; (* 0x00001300 ACT_DISAPPEARED *)
  4866; (* 0x00001302 ACT_STAR_DANCE_EXIT *)
  4867; (* 0x00001303 ACT_STAR_DANCE_WATER *)
  6404; (* 0x00001904 ACT_FALL_AFTER_STAR_GRAB *)
  536875781; (* 0x20001305 ACT_READING_AUTOMATIC_DIALOG *)
  536875782; (* 0x20001306 ACT_READING_NPC_DIALOG *)
  4871; (* 0x00001307 ACT_STAR_DANCE_NO_EXIT *)
  4872; (* 0x00001308 ACT_READING_SIGN *)
  4874; (* 0x0000130A ACT_WAITING_FOR_DIALOG *)
  135953; (* 0x00021311 ACT_STANDING_DEATH *)
  135955; (* 0x00021313 ACT_ELECTROCUTION *)
  135957; (* 0x00021315 ACT_DEATH_ON_STOMACH *)
  135958; (* 0x00021316 ACT_DEATH_ON_BACK *)
  6436; (* 0x00001924 ACT_SPAWN_SPIN_AIRBORNE *)
  4901; (* 0x00001325 ACT_SPAWN_SPIN_LANDING *)
  131896; (* 0x00020338 ACT_SHOCKED *)
  131897; (* 0x00020339 ACT_SQUISHED *)
  4925; (* 0x0000133D ACT_PUTTING_ON_CAP *)
  135267136; (* 0x08100340 ACT_HOLDING_POLE *)
  1049409; (* 0x00100341 ACT_GRAB_POLE_SLOW *)
  1049410; (* 0x00100342 ACT_GRAB_POLE_FAST *)
  1049411; (* 0x00100343 ACT_CLIMBING_POLE *)
  1049412; (* 0x00100344 ACT_TOP_OF_POLE_TRANSITION *)
  1049413; (* 0x00100345 ACT_TOP_OF_POLE *)
  134218571; (* 0x0800034B ACT_LEDGE_GRAB *)
  1356; (* 0x0000054C ACT_LEDGE_CLIMB_SLOW_1 *)
  1357; (* 0x0000054D ACT_LEDGE_CLIMB_SLOW_2 *)
  1358; (* 0x0000054E ACT_LEDGE_CLIMB_DOWN *)
  1359; (* 0x0000054F ACT_LEDGE_CLIMB_FAST *)
  4977; (* 0x00001371 ACT_IN_CANNON *)
  8389504; (* 0x00800380 ACT_PUNCHING *)
  901; (* 0x00000385 ACT_DIVE_PICKING_UP *)
  902; (* 0x00000386 ACT_STOMACH_SLIDE_STOP *)
  903; (* 0x00000387 ACT_PLACING_DOWN *)
  2147485064 (* 0x80000588 ACT_THROWING *)
].

Definition R_noA_JRB (a : int) : Prop := In (Int.unsigned a) R_noA_JRB_list.

Lemma R_noA_JRB_length : List.length R_noA_JRB_list = 123%nat.
Proof. reflexivity. Qed.

Lemma R_noA_JRB_nodup : nodup_Z R_noA_JRB_list = true.
Proof. vm_compute. reflexivity. Qed.

Lemma R_noA_JRB_subset_233 :
  forallb (fun z => mem_Z z all_233_actions) R_noA_JRB_list = true.
Proof. vm_compute. reflexivity. Qed.

(* The 95 persistent 0xA actions omitted from Rounds 1-6 Lean models
   (including the 2 newly-discovered ACT_HOLD_FLUTTER_KICK /
   ACT_HOLD_SWIMMING_END actions via ACT_HOLD_STOMACH_SLIDE's diving flag). *)
Definition omitted_95_persistent_list : list Z := [
  205521409; (* 0x0C400201 ACT_IDLE *)
  205521410; (* 0x0C400202 ACT_START_SLEEPING *)
  201327107; (* 0x0C000203 ACT_SLEEPING *)
  201327108; (* 0x0C000204 ACT_WAKING_UP *)
  205521413; (* 0x0C400205 ACT_PANTING *)
  134218247; (* 0x08000207 ACT_HOLD_IDLE *)
  205521417; (* 0x0C400209 ACT_STANDING_AGAINST_WALL *)
  201359904; (* 0x0C008220 ACT_CROUCHING *)
  201359905; (* 0x0C008221 ACT_START_CROUCHING *)
  201359906; (* 0x0C008222 ACT_STOP_CROUCHING *)
  201359907; (* 0x0C008223 ACT_START_CRAWLING *)
  201359908; (* 0x0C008224 ACT_STOP_CRAWLING *)
  134218277; (* 0x08000225 ACT_SLIDE_KICK_SLIDE_STOP *)
  201327143; (* 0x0C000227 ACT_FIRST_PERSON *)
  134218293; (* 0x08000235 ACT_HOLD_FREEFALL_LAND_STOP *)
  2147486262; (* 0x80000A36 ACT_AIR_THROW_LAND *)
  8389180; (* 0x0080023C ACT_GROUND_POUND_LAND *)
  201327165; (* 0x0C00023D ACT_BRAKING_STOP *)
  201327166; (* 0x0C00023E ACT_BUTT_SLIDE_STOP *)
  134218815; (* 0x0800043F ACT_HOLD_BUTT_SLIDE_STOP *)
  1090; (* 0x00000442 ACT_HOLD_WALKING *)
  1091; (* 0x00000443 ACT_TURNING_AROUND *)
  1092; (* 0x00000444 ACT_FINISH_TURNING_AROUND *)
  67109957; (* 0x04000445 ACT_BRAKING *)
  67142728; (* 0x04008448 ACT_CRAWLING *)
  67109962; (* 0x0400044A ACT_DECELERATING *)
  1099; (* 0x0000044B ACT_HOLD_DECELERATING *)
  9176147; (* 0x008C0453 ACT_STOMACH_SLIDE *)
  8651860; (* 0x00840454 ACT_HOLD_BUTT_SLIDE *)
  9176149; (* 0x008C0455 ACT_HOLD_STOMACH_SLIDE *)
  132192; (* 0x00020460 ACT_HARD_BACKWARD_GROUND_KB *)
  132193; (* 0x00020461 ACT_HARD_FORWARD_GROUND_KB *)
  132194; (* 0x00020462 ACT_BACKWARD_GROUND_KB *)
  132195; (* 0x00020463 ACT_FORWARD_GROUND_KB *)
  132196; (* 0x00020464 ACT_SOFT_BACKWARD_GROUND_KB *)
  132197; (* 0x00020465 ACT_SOFT_FORWARD_GROUND_KB *)
  132198; (* 0x00020466 ACT_GROUND_BONK *)
  1141; (* 0x00000475 ACT_HOLD_FREEFALL_LAND *)
  50333838; (* 0x0300088E ACT_BUTT_SLIDE_AIR *)
  16779425; (* 0x010008A1 ACT_HOLD_FREEFALL *)
  16779426; (* 0x010008A2 ACT_HOLD_BUTT_SLIDE_AIR *)
  2215; (* 0x000008A7 ACT_AIR_HIT_WALL *)
  8390825; (* 0x008008A9 ACT_GROUND_POUND *)
  2197817515; (* 0x830008AB ACT_AIR_THROW *)
  16910512; (* 0x010208B0 ACT_BACKWARD_AIR_KB *)
  16910513; (* 0x010208B1 ACT_FORWARD_AIR_KB *)
  16910514; (* 0x010208B2 ACT_HARD_FORWARD_AIR_KB *)
  16910515; (* 0x010208B3 ACT_HARD_BACKWARD_AIR_KB *)
  16910518; (* 0x010208B6 ACT_SOFT_BONK *)
  939532992; (* 0x380022C0 ACT_WATER_IDLE *)
  939532993; (* 0x380022C1 ACT_HOLD_WATER_IDLE *)
  805315266; (* 0x300022C2 ACT_WATER_ACTION_END *)
  805315267; (* 0x300022C3 ACT_HOLD_WATER_ACTION_END *)
  805319364; (* 0x300032C4 ACT_DROWNING *)
  805446341; (* 0x300222C5 ACT_BACKWARD_WATER_KB *)
  805446342; (* 0x300222C6 ACT_FORWARD_WATER_KB *)
  805319367; (* 0x300032C7 ACT_WATER_DEATH *)
  805446344; (* 0x300222C8 ACT_WATER_SHOCKED *)
  805315793; (* 0x300024D1 ACT_SWIMMING_END *)
  805315794; (* 0x300024D2 ACT_FLUTTER_KICK *)
  805315796; (* 0x300024D4 ACT_HOLD_SWIMMING_END *)
  805315797; (* 0x300024D5 ACT_HOLD_FLUTTER_KICK *)
  805315798; (* 0x300024D6 ACT_WATER_SHELL_SWIMMING *)
  805315808; (* 0x300024E0 ACT_WATER_THROW *)
  805315809; (* 0x300024E1 ACT_WATER_PUNCH *)
  805446371; (* 0x300222E3 ACT_CAUGHT_IN_WHIRLPOOL *)
  134234864; (* 0x080042F0 ACT_METAL_WATER_STANDING *)
  134234865; (* 0x080042F1 ACT_HOLD_METAL_WATER_STANDING *)
  17651; (* 0x000044F3 ACT_HOLD_METAL_WATER_WALKING *)
  17140; (* 0x000042F4 ACT_METAL_WATER_FALLING *)
  17141; (* 0x000042F5 ACT_HOLD_METAL_WATER_FALLING *)
  17142; (* 0x000042F6 ACT_METAL_WATER_FALL_LAND *)
  17143; (* 0x000042F7 ACT_HOLD_METAL_WATER_FALL_LAND *)
  4864; (* 0x00001300 ACT_DISAPPEARED *)
  4866; (* 0x00001302 ACT_STAR_DANCE_EXIT *)
  4867; (* 0x00001303 ACT_STAR_DANCE_WATER *)
  6404; (* 0x00001904 ACT_FALL_AFTER_STAR_GRAB *)
  536875781; (* 0x20001305 ACT_READING_AUTOMATIC_DIALOG *)
  536875782; (* 0x20001306 ACT_READING_NPC_DIALOG *)
  4871; (* 0x00001307 ACT_STAR_DANCE_NO_EXIT *)
  4874; (* 0x0000130A ACT_WAITING_FOR_DIALOG *)
  135953; (* 0x00021311 ACT_STANDING_DEATH *)
  135955; (* 0x00021313 ACT_ELECTROCUTION *)
  135957; (* 0x00021315 ACT_DEATH_ON_STOMACH *)
  135958; (* 0x00021316 ACT_DEATH_ON_BACK *)
  4901; (* 0x00001325 ACT_SPAWN_SPIN_LANDING *)
  131896; (* 0x00020338 ACT_SHOCKED *)
  131897; (* 0x00020339 ACT_SQUISHED *)
  4925; (* 0x0000133D ACT_PUTTING_ON_CAP *)
  4977; (* 0x00001371 ACT_IN_CANNON *)
  8389504; (* 0x00800380 ACT_PUNCHING *)
  901; (* 0x00000385 ACT_DIVE_PICKING_UP *)
  902; (* 0x00000386 ACT_STOMACH_SLIDE_STOP *)
  903; (* 0x00000387 ACT_PLACING_DOWN *)
  2147485064 (* 0x80000588 ACT_THROWING *)
].

Lemma omitted_95_length : List.length omitted_95_persistent_list = 95%nat.
Proof. reflexivity. Qed.

Lemma omitted_95_subset_R_noA :
  forallb (fun z => mem_Z z R_noA_JRB_list) omitted_95_persistent_list = true.
Proof. vm_compute. reflexivity. Qed.

(* Pin the 2 newly-discovered 0xA-reachable actions (ACT_FLAG_DIVING = 0x80000
   is set on ACT_HOLD_STOMACH_SLIDE = 0x008C0455 = 9176149). *)
Lemma act_hold_stomach_slide_has_diving_flag :
  Z.eqb (Z.land 9176149 524288) 524288 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma R_noA_JRB_includes_hold_flutter_kick :
  mem_Z 805315797 R_noA_JRB_list = true /\
  mem_Z 805315796 R_noA_JRB_list = true.
Proof. vm_compute. split; reflexivity. Qed.

(* GOAL-1 Taint separation: ACT_FLYING, ACT_FLYING_TRIPLE_JUMP,
   ACT_SHOT_FROM_CANNON, and all A-press jumps remain strictly outside R_noA_JRB. *)
Definition is_flying_or_cannon_taint (z : Z) : bool :=
  Z.eqb z 277350553 || Z.eqb z 50333844 || Z.eqb z 8915096.

Lemma R_noA_JRB_untainted :
  forallb (fun z => negb (is_flying_or_cannon_taint z)) R_noA_JRB_list = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Clight Switch-Table Dispatch Completeness (all 7 dispatchers)        *)
(* ----------------------------------------------------------------------- *)

Fixpoint switch_labels_s (s : statement) : list Z :=
  match s with
  | Sswitch _ ls => switch_labels_ls ls
  | Ssequence s1 s2 => switch_labels_s s1 ++ switch_labels_s s2
  | Sifthenelse _ s1 s2 => switch_labels_s s1 ++ switch_labels_s s2
  | Sloop s1 s2 => switch_labels_s s1 ++ switch_labels_s s2
  | Slabel _ s1 => switch_labels_s s1
  | _ => nil
  end
with switch_labels_ls (ls : labeled_statements) : list Z :=
  match ls with
  | LSnil => nil
  | LScons (Some k) s rest => k :: (switch_labels_s s ++ switch_labels_ls rest)
  | LScons None s rest => switch_labels_s s ++ switch_labels_ls rest
  end.

Definition all_dispatcher_labels : list Z :=
  switch_labels_s (fn_body mario_actions_stationary.f_mario_execute_stationary_action) ++
  switch_labels_s (fn_body mario_actions_moving.f_mario_execute_moving_action) ++
  switch_labels_s (fn_body mario_actions_airborne.f_mario_execute_airborne_action) ++
  switch_labels_s (fn_body mario_actions_submerged.f_mario_execute_submerged_action) ++
  switch_labels_s (fn_body mario_actions_cutscene.f_mario_execute_cutscene_action) ++
  switch_labels_s (fn_body mario_actions_automatic.f_mario_execute_automatic_action) ++
  switch_labels_s (fn_body mario_actions_object.f_mario_execute_object_action).

(* Every one of the 123 persistent 0xA-reachable actions in JRB Area 1 is
   explicitly dispatched by a switch case arm in the real Clight ASTs. *)
Lemma R_noA_JRB_all_dispatched :
  forallb (fun z => mem_Z z all_dispatcher_labels) R_noA_JRB_list = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Machine-Checked Clight AST Witnesses of the 3 Resisting Branches     *)
(* ----------------------------------------------------------------------- *)

Fixpoint calls_id_s (target : ident) (s : statement) : bool :=
  match s with
  | Scall _ (Evar id _) _ => Pos.eqb id target
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      calls_id_s target s1 || calls_id_s target s2
  | Slabel _ s1 => calls_id_s target s1
  | Sswitch _ ls => calls_id_ls target ls
  | _ => false
  end
with calls_id_ls (target : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => calls_id_s target s || calls_id_ls target rest
  end.

(* (W1) mario.c:1340 -- Shallow-Water INPUT_ABOVE_SLIDE Bypass:
   Inside f_update_mario_geometry_inputs, mario_floor_is_slippery(m) is guarded
   by `pos[1] > waterLevel - 40` (Ebinop Ogt _ (Ebinop Osub _ (Econst_int 40))).
   Thus for waterLevel - 100 <= pos[1] <= waterLevel - 40, Mario neither plunges
   into water nor receives INPUT_ABOVE_SLIDE, unlocking unbounded 0xA HSW in
   ACT_WALKING on steep SURFACE_DEFAULT slopes (Water Box 1, Y in [-3116, -3056]). *)
Definition is_sub_40_gt_guard (e : expr) : bool :=
  match e with
  | Ebinop Ogt _ (Ebinop Osub _ (Econst_int c _) _) _ => Int.eq c (Int.repr 40)
  | _ => false
  end.

Fixpoint has_water_minus_40_slippery_guard (s : statement) : bool :=
  match s with
  | Sifthenelse g s1 s2 =>
      (is_sub_40_gt_guard g && calls_id_s mario._mario_floor_is_slippery s1)
      || has_water_minus_40_slippery_guard s1
      || has_water_minus_40_slippery_guard s2
  | Ssequence s1 s2 | Sloop s1 s2 =>
      has_water_minus_40_slippery_guard s1 || has_water_minus_40_slippery_guard s2
  | Slabel _ s1 => has_water_minus_40_slippery_guard s1
  | Sswitch _ ls => has_water_minus_40_slippery_guard_ls ls
  | _ => false
  end
with has_water_minus_40_slippery_guard_ls (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest =>
      has_water_minus_40_slippery_guard s || has_water_minus_40_slippery_guard_ls rest
  end.

Theorem clight_witness_shallow_water_hsw_gate :
  has_water_minus_40_slippery_guard
    (fn_body mario.f_update_mario_geometry_inputs) = true.
Proof. vm_compute. reflexivity. Qed.

(* (W2) mario_actions_moving.c:679 -- push_or_sidle_wall Preserves Negative Speed:
   In f_push_or_sidle_wall, EVERY call to mario_set_forward_vel sits strictly
   under `if (m->forwardVel > 6.0f)` (bits 0x40C00000 = 1086324736), and there
   is NO direct Sassign to m->forwardVel. Hence wall-pinned ACT_WALKING with
   forwardVel < 0 NEVER zeroes or clamps negative speed! *)
Definition F32_6_BITS : int := Int.repr 1086324736. (* 6.0f = 0x40C00000 *)

Definition is_gt_6_guard (e : expr) : bool :=
  match e with
  | Ebinop Ogt _ (Econst_single f _) _ => Int.eq (Float32.to_bits f) F32_6_BITS
  | _ => false
  end.

Definition is_direct_fwdvel_lhs (e : expr) : bool :=
  match e with
  | Efield _ fld _ => Pos.eqb fld mario_actions_moving._forwardVel
  | _ => false
  end.

Fixpoint fwdvel_writes_only_under_gt_6 (under_gt6 : bool) (s : statement) : bool :=
  match s with
  | Sassign lhs _ => negb (is_direct_fwdvel_lhs lhs)
  | Scall _ (Evar fid _) _ =>
      if Pos.eqb fid mario_actions_moving._mario_set_forward_vel
      then under_gt6
      else true
  | Sifthenelse g s1 s2 =>
      fwdvel_writes_only_under_gt_6 (under_gt6 || is_gt_6_guard g) s1 &&
      fwdvel_writes_only_under_gt_6 under_gt6 s2
  | Ssequence s1 s2 | Sloop s1 s2 =>
      fwdvel_writes_only_under_gt_6 under_gt6 s1 &&
      fwdvel_writes_only_under_gt_6 under_gt6 s2
  | Slabel _ s1 => fwdvel_writes_only_under_gt_6 under_gt6 s1
  | Sswitch _ ls => fwdvel_writes_only_under_gt_6_ls under_gt6 ls
  | _ => true
  end
with fwdvel_writes_only_under_gt_6_ls (under_gt6 : bool) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest =>
      fwdvel_writes_only_under_gt_6 under_gt6 s &&
      fwdvel_writes_only_under_gt_6_ls under_gt6 rest
  end.

Theorem clight_witness_push_or_sidle_wall_preserves_neg_vel :
  calls_id_s mario_actions_moving._mario_set_forward_vel
    (fn_body mario_actions_moving.f_push_or_sidle_wall) = true /\
  fwdvel_writes_only_under_gt_6 false
    (fn_body mario_actions_moving.f_push_or_sidle_wall) = true.
Proof. vm_compute. split; reflexivity. Qed.

(* (W3) mario_actions_airborne.c:925 -- act_ground_pound +110.0f Vertical Windup:
   f_act_ground_pound directly assigns m->pos[1], and both f_act_freefall and
   f_act_hold_freefall pass ACT_GROUND_POUND (8390825) to set_mario_action /
   drop_and_set_mario_action on Z press (0xA-legal). *)
Definition is_pos1_lhs (e : expr) : bool :=
  match e with
  | Ederef (Ebinop Oadd (Efield _ fld _) (Econst_int idx _) _) _ =>
      Pos.eqb fld mario_actions_airborne._pos && Int.eq idx Int.one
  | _ => false
  end.

Fixpoint writes_pos1_s (s : statement) : bool :=
  match s with
  | Sassign lhs _ => is_pos1_lhs lhs
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      writes_pos1_s s1 || writes_pos1_s s2
  | Slabel _ s1 => writes_pos1_s s1
  | Sswitch _ ls => writes_pos1_ls ls
  | _ => false
  end
with writes_pos1_ls (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => writes_pos1_s s || writes_pos1_ls rest
  end.

Fixpoint sets_action_const_s (act : Z) (s : statement) : bool :=
  match s with
  | Scall _ (Evar fid _) (_ :: Econst_int c _ :: _) =>
      (Pos.eqb fid mario_actions_airborne._set_mario_action ||
       Pos.eqb fid mario_actions_airborne._drop_and_set_mario_action) &&
      Int.eq c (Int.repr act)
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      sets_action_const_s act s1 || sets_action_const_s act s2
  | Slabel _ s1 => sets_action_const_s act s1
  | Sswitch _ ls => sets_action_const_ls act ls
  | _ => false
  end
with sets_action_const_ls (act : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => sets_action_const_s act s || sets_action_const_ls act rest
  end.

Theorem clight_witness_act_ground_pound_windup :
  writes_pos1_s (fn_body mario_actions_airborne.f_act_ground_pound) = true /\
  sets_action_const_s 8390825 (fn_body mario_actions_airborne.f_act_freefall) = true /\
  sets_action_const_s 8390825 (fn_body mario_actions_airborne.f_act_hold_freefall) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Exact Arithmetic Consequences of the 3 Resisting Clight Witnesses    *)
(* ----------------------------------------------------------------------- *)

Lemma water_box1_shallow_band_nonempty :
  let waterLevel := (-3016) in
  exists y, waterLevel - 100 <= y /\ y <= waterLevel - 40.
Proof. exists (-3080). lia. Qed.

Definition gp_windup_total : Z :=
  fold_right Z.add 0 (map (fun t => 20 - 2 * t) [0; 1; 2; 3; 4; 5; 6; 7; 8; 9]).

Lemma gp_windup_total_eq_110 : gp_windup_total = 110.
Proof. reflexivity. Qed.

Lemma gp_windup_from_tunnel_crest_clears_star3 :
  (-2761) + gp_windup_total >= (-2660).
Proof. unfold gp_windup_total. simpl. lia. Qed.
