(* spine-root: the sweep census behind BhvStep.native_res (the residual
   CALL_NATIVE row the capstones' objects rows carry inside rest_keeps). *)
(* ======================================================================= *)
(* NativeSweep.v -- WHICH native_res CASES CAN AN INV-STATE REACH, AND     *)
(* WHICH CAN BREAK THE SCRIPT CLAUSE? (GOAL 2 objects, 2026-11-13)         *)
(*                                                                         *)
(* native_res is asked at Qs := ObjFamily.Qfam, per (script, word, native) *)
(* site: every CALL_NATIVE word of a special script, every native without  *)
(* a nullary SFR' entry at a generic script.  74 sites (res_sites; 79      *)
(* before 2026-12-25, when ObjSelf's walk learned local out-cells: the     *)
(* tree leaf, tree snow and white puff loops, and two dead sites' natives, *)
(* became bulk natives, footprint and values proved).                      *)
(*                                                                         *)
(* 1 DEAD sites (23 since 2026-12-25, 24 since 2026-11-25, 11 before): the *)
(*   script is not in ObjWorld.live_bhvs (a cut exclamation-box content,   *)
(*   the jumping box, a star-family script, or a water spawner).  Qfam     *)
(*   contains In (v_s st) live_bhvs, so the row's premise Qs st is false   *)
(*   there (dead_site_vacuous, proved): TRUE, nothing asked.               *)
(* 2 LIVE sites (51; 48 natives): the real surface.  For the SCRIPT clause *)
(*   (obj_w: every slot runs a live script) the detector unlive_reach      *)
(*   lists the non-live behaviors in a native's reference closure (over    *)
(*   the generated ASTs).  Five natives reach one (unlive_reach_value):    *)
(*   - try_do_mario_debug_object_spawn: gated by obj_w's DEBUG clause;     *)
(*   - bhv_exclamation_box_loop: through sExclamationBoxContents, indexed  *)
(*     by the box's oBehParams2ndByte, which obj_w does NOT pin (BoxCensus *)
(*     resolves the real boxes' ids, a census).  FOUND: an INV-state with  *)
(*     a box slot in act 4 whose byte is 3 spawns bhvKoopaShell.           *)
(*     REPAIRED 2026-11-14 (INV strengthened, no transfer proof): the slot *)
(*     table's row 2 (ObjWorld.box_at) pins the byte of a slot running the *)
(*     box script to BoxCensus.box_ids (box_row_census below).             *)
(*   - since the star-family cut (section 5): bhv_hidden_red_coin_star_    *)
(*     loop, bhv_hidden_red_coin_star_init, bhv_mario_update.  Each now    *)
(*     carries, inside native_res, "spawns no star-family member": OPEN.   *)
(*   For the other 43 natives no spawn can leave live_bhvs.                *)
(* 3 red_ok's "no slot is a bhvStarSpawnCoordinates": only two live        *)
(*   residual natives reach that behavior (star_reach_value):              *)
(*   bhv_hidden_red_coin_star_loop and bhv_mario_update.                   *)
(*                                                                         *)
(* A census, not a proof of native_res: the row stays inside rest_keeps.   *)
(* The per-case verdicts read off it are in the proof-discipline skill's   *)
(* open surface and docs/TRUST.md row 0.7.                                 *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String Lia.
From compcert Require Import Integers AST Ctypesdefs.
From compcert Require Coqlib Values Memory Globalenvs Clight.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM BehaviorScripts.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep ObjFamily ObjFrame BoxCensus WMotRLevel WMotRWorld.
From SM64.Generated Require debug behavior_actions behavior_data.
Import ListNotations.
Local Open Scope Z_scope.

Definition live (s : ident) : bool := existsb (Pos.eqb s) ObjWorld.live_bhvs.
Definition sp (s : ident) : bool := existsb (Pos.eqb s) BhvStep.sp_scripts.
Definition site : Type := (ident * nat * ident)%type.
Definition site_eqb (x y : site) : bool :=
  let '(s, i, f) := x in let '(s', i', f') := y in Pos.eqb s s' && Nat.eqb i i' && Pos.eqb f f'.
Fixpoint sdd (l : list site) : list site :=
  match l with [] => [] | x :: l' => if existsb (site_eqb x) l' then sdd l' else x :: sdd l' end.
Definition res_sites : list site :=
  sdd (flat_map (fun st =>
         map (fun f => (v_s st, v_i st, f))
             (filter (fun f => sp (v_s st) || negb (BhvStep.has_null f ObjFrame.self_tab_n)) (BhvStep.cn_st st)))
       vm_tab).
Definition dead_sites : list site := filter (fun x => negb (live (fst (fst x)))) res_sites.
Definition live_sites : list site := filter (fun x => live (fst (fst x))) res_sites.
Definition live_res_natives : list ident := BhvStep.idd (map snd live_sites).
Definition unlive_reach (f : ident) : list ident :=
  filter (fun x => is_bhv_sym x && negb (live x)) (closure_of [f]).
Definition sname (x : site) := (string_of_ident (fst (fst x)), snd (fst x), string_of_ident (snd x)).

Definition SSC : ident := ident_of_string "bhvStarSpawnCoordinates".

Lemma sweep_counts :
  (List.length res_sites, List.length dead_sites, List.length live_sites, List.length live_res_natives)
  = (74, 23, 51, 48)%nat.
Proof. vm_compute. reflexivity. Qed.

(* 2026-11-25: the 13 star-family sites joined the 11 (section 5) *)
Lemma dead_sites_value : map sname dead_sites =
  [("bhvJumpingBox", 8%nat, "bhv_jumping_box_loop");
   ("bhvBlueCoinJumping", 8%nat, "bhv_blue_coin_jumping_loop");
   ("bhvBlueCoinJumping", 5%nat, "bhv_blue_coin_sliding_jumping_init");
   ("bhvBowserKeyCourseExit", 5%nat, "bhv_bowser_key_course_exit_loop");
   ("bhvBowserKeyUnlockDoor", 5%nat, "bhv_bowser_key_unlock_door_loop");
   ("bhvVanishCap", 5%nat, "bhv_wing_vanish_cap_loop");
   ("bhv1UpRunningAway", 10%nat, "bhv_1up_running_away_loop");
   ("bhvKoopaShell", 8%nat, "bhv_koopa_shell_loop");
   ("bhvKoopaShellUnderwater", 3%nat, "bhv_koopa_shell_underwater_loop");
   ("bhvStar", 4%nat, "bhv_collect_star_init");
   ("bhvStarSpawnCoordinates", 7%nat, "bhv_star_spawn_loop");
   ("bhvStarSpawnCoordinates", 4%nat, "bhv_star_spawn_init");
   ("bhvStarSpawnCoordinates", 2%nat, "bhv_collect_star_init");
   ("bhvSpawnedStarNoLevelExit", 6%nat, "bhv_spawned_star_loop");
   ("bhvShallowWaterSplash", 7%nat, "bhv_shallow_water_splash_init");
   ("bhvSingleCoinGetsSpawned", 11%nat, "bhv_spawned_coin_loop");
   ("bhvSingleCoinGetsSpawned", 3%nat, "bhv_spawned_coin_init");
   ("bhvCelebrationStar", 5%nat, "bhv_celebration_star_loop");
   ("bhvUnlockDoorStar", 5%nat, "bhv_unlock_door_star_loop");
   ("bhvUnlockDoorStar", 2%nat, "bhv_unlock_door_star_init");
   ("bhvEndToad", 6%nat, "bhv_end_toad_loop");
   ("bhvEndPeach", 6%nat, "bhv_end_peach_loop");
   ("bhvMetalCap", 5%nat, "bhv_metal_cap_loop")]%string.
Proof. vm_compute. reflexivity. Qed.

(* the special scripts' live sites: the 15 cases that need a transfer proof each
   (12 before 2026-11-29 C5; bhvRedCoin's three joined.  They were already
   residual sites -- none of its callees has a nullary SFR' entry -- so
   res_sites / live_sites did not move; only their class did) *)
Lemma special_live_sites_value : map sname (filter (fun x => sp (fst (fst x))) live_sites) =
  [("bhvHiddenRedCoinStar", 5%nat, "bhv_hidden_red_coin_star_loop");
   ("bhvHiddenRedCoinStar", 2%nat, "bhv_hidden_red_coin_star_init");
   ("bhvPoleGrabbing", 9%nat, "bhv_pole_base_loop");
   ("bhvPoleGrabbing", 5%nat, "bhv_pole_init");
   ("bhvRedCoin", 10%nat, "bhv_red_coin_loop");
   ("bhvRedCoin", 7%nat, "bhv_red_coin_init");
   ("bhvRedCoin", 5%nat, "bhv_init_room");
   ("bhvCannon", 12%nat, "bhv_cannon_base_loop");
   ("bhvCannonClosed", 10%nat, "load_object_collision_model");
   ("bhvCannonClosed", 8%nat, "bhv_cannon_closed_loop");
   ("bhvCannonClosed", 5%nat, "bhv_cannon_closed_init");
   ("bhvExclamationBox", 8%nat, "bhv_exclamation_box_loop");
   ("bhvMario", 11%nat, "try_do_mario_debug_object_spawn");
   ("bhvMario", 9%nat, "bhv_mario_update");
   ("bhvMario", 7%nat, "try_print_debug_mario_level_info")]%string.
Proof. vm_compute. reflexivity. Qed.

(* 1: the row asks nothing at a dead site *)
Lemma dead_site_vacuous : forall s0 st, ObjFamily.Qfam s0 st -> live (v_s st) = true.
Proof.
  intros s0 st H. unfold live. apply existsb_exists. exists (v_s st).
  split; [ exact (ObjFamily.Qfam_live s0 st H) | apply Pos.eqb_refl ].
Qed.

Lemma dead_site_no_Q : forall s0 st, live (v_s st) = false -> ~ ObjFamily.Qfam s0 st.
Proof. intros s0 st E Q. rewrite (dead_site_vacuous s0 st Q) in E. discriminate E. Qed.

Lemma dead_sites_dead : forallb (fun x => negb (live (fst (fst x)))) dead_sites = true.
Proof. vm_compute. reflexivity. Qed.

(* 2: the SCRIPT clause's candidates *)
Lemma unlive_reach_value :
  map string_of_ident (filter (fun f => match unlive_reach f with [] => false | _ => true end) live_res_natives)
  = ["bhv_hidden_red_coin_star_loop"; "bhv_hidden_red_coin_star_init"; "bhv_exclamation_box_loop";
     "try_do_mario_debug_object_spawn"; "bhv_mario_update"]%string.
Proof. vm_compute. reflexivity. Qed.

(* 3: who can bring a bhvStarSpawnCoordinates into being *)
Lemma star_reach_value :
  map string_of_ident (filter (fun f => existsb (Pos.eqb SSC) (closure_of [f])) live_res_natives)
  = ["bhv_hidden_red_coin_star_loop"; "bhv_mario_update"]%string.
Proof. vm_compute. reflexivity. Qed.

(* 2, REPAIRED 2026-11-14: obj_w's slot table pins a box slot's contents
   byte (ObjWorld.box_at) to exactly the census's ids of WMotR's boxes *)
Lemma box_row_census : forall p, (p = Int.zero \/ p = Int.repr 7) <-> In (Int.signed p) BoxCensus.box_ids.
Proof.
  intros p. rewrite BoxCensus.box_ids_value. cbn [In]. split.
  - intros [-> | ->]; [ right; left | left ]; reflexivity.
  - intros [E | [E | []]]; [ right | left ]; rewrite <- (Int.repr_signed p), <- E; reflexivity.
Qed.

(* 4 (2026-11-24): the NOT DECIDED live natives, classed by what their
   reference closure (generated ASTs) reaches.  A census: it names which
   sites can create / free a slot or read Mario at all; it proves no site. *)
Definition reach (x : string) (f : ident) : bool :=
  existsb (Pos.eqb (ident_of_string x)) (closure_of [f]).
Definition spawns (f : ident) : bool := reach "allocate_object" f || reach "unload_object" f.
Definition sees_mario (f : ident) : bool := reach "gMarioStates" f || reach "gMarioObject" f.
Definition closed_native (f : ident) : bool :=
  negb (spawns f || sees_mario f || reach "load_object_collision_model" f || reach "gMarioPlatform" f
        || reach "cur_obj_nearest_object_with_behavior" f || reach "save_file_set_flags" f).

Lemma reach_counts :
  (List.length (filter closed_native live_res_natives),
   List.length (filter spawns live_res_natives),
   List.length (filter sees_mario live_res_natives)) = (4, 37, 19)%nat.
Proof. vm_compute. reflexivity. Qed.
(* (before the 2026-11-25 star-family cut: (12, 42, 22) of 62) *)

(* the 4 live residual natives that reach none of those: no slot is
   created or freed, Mario is not read *)
Lemma closed_natives_value : map string_of_ident (filter closed_native live_res_natives) =
  ["bhv_pole_init"; "bhv_init_room"; "bhv_cannon_base_loop";
   "try_print_debug_mario_level_info"]%string.
Proof. vm_compute. reflexivity. Qed.

(* 5 (2026-11-24) FOUND: live_bhvs held the star family.  script_ok
   admitted a slot that runs bhvStar / bhvStarSpawnCoordinates, and at such
   a slot native_res asked bhv_collect_star_init, which stores
   INTERACT_STAR: KIND breaks.
   RESTATED 2026-11-25 (C1, a strengthening of the invariant; it closes
   nothing): the family is cut from live_bhvs (ObjWorld.star_cut), so its
   13 sites are dead sites (star_fam_sites_value; star_site_no_Q: the row
   asks nothing there).  The false case MOVES: each live native that can
   spawn a member (star_spawners_value) must now show inside native_res
   that it spawns none, else the spawned slot leaves script_ok.  OPEN,
   undischarged:
   - bhv_hidden_red_coin_star_loop (bhvStarSpawnCoordinates; guard: row 1,
     oAction 0 -- by reading, no transfer proof);
   - bhv_hidden_red_coin_star_init (bhvStar; guard: a live red coin, the
     open red-coin count, FOUND);
   - bhv_mario_update (8 members through Mario's star-dance / key-door /
     ending actions; guard: Phi's R_noA action set, no transfer proof);
   - bhv_exclamation_box_loop (bhvSpawnedStarNoLevelExit through
     sExclamationBoxContents; guard: row 2, byte 0 or 7, no transfer proof). *)
Definition star_fam : list ident := ObjWorld.star_cut.
Definition in_fam (x : ident) : bool := existsb (Pos.eqb x) star_fam.

Lemma star_fam_dead : forallb (fun s => negb (live s)) star_fam = true.
Proof. vm_compute. reflexivity. Qed.

Lemma star_fam_no_live_site : filter (fun x => in_fam (fst (fst x))) live_sites = [].
Proof. vm_compute. reflexivity. Qed.

(* a star-family state is no Qfam state: native_res asks nothing there *)
Lemma star_site_no_Q : forall s0 st, in_fam (v_s st) = true -> ~ ObjFamily.Qfam s0 st.
Proof.
  intros s0 st H. apply dead_site_no_Q. unfold in_fam in H.
  apply existsb_exists in H as (y & Hy & E). apply Pos.eqb_eq in E. rewrite E.
  pose proof (proj1 (forallb_forall _ _) star_fam_dead y Hy) as D. cbv beta in D.
  exact (proj1 (Bool.negb_true_iff _) D).
Qed.

(* the live natives that can spawn a member: each carries the open
   "spawns no star-family member" inside native_res *)
Lemma star_spawners_value :
  map string_of_ident (filter (fun f => existsb in_fam (closure_of [f])) live_res_natives) =
  ["bhv_hidden_red_coin_star_loop"; "bhv_hidden_red_coin_star_init"; "bhv_exclamation_box_loop";
   "bhv_mario_update"]%string.
Proof. vm_compute. reflexivity. Qed.

(* the family's 12 residual sites, now dead (bhvStar's bhv_init_room is a
   bulk native since 2026-12-25) *)
Lemma star_fam_sites_value : map sname (filter (fun x => in_fam (fst (fst x))) dead_sites) =
  [("bhvBowserKeyCourseExit", 5%nat, "bhv_bowser_key_course_exit_loop");
   ("bhvBowserKeyUnlockDoor", 5%nat, "bhv_bowser_key_unlock_door_loop");
   ("bhvStar", 4%nat, "bhv_collect_star_init");
   ("bhvStarSpawnCoordinates", 7%nat, "bhv_star_spawn_loop");
   ("bhvStarSpawnCoordinates", 4%nat, "bhv_star_spawn_init");
   ("bhvStarSpawnCoordinates", 2%nat, "bhv_collect_star_init");
   ("bhvSpawnedStarNoLevelExit", 6%nat, "bhv_spawned_star_loop");
   ("bhvCelebrationStar", 5%nat, "bhv_celebration_star_loop");
   ("bhvUnlockDoorStar", 5%nat, "bhv_unlock_door_star_loop");
   ("bhvUnlockDoorStar", 2%nat, "bhv_unlock_door_star_init");
   ("bhvEndToad", 6%nat, "bhv_end_toad_loop");
   ("bhvEndPeach", 6%nat, "bhv_end_peach_loop")]%string.
Proof. vm_compute. reflexivity. Qed.

Lemma star_fam_referrers :
  map string_of_ident (filter (fun x => existsb in_fam (refs_of x)) wmotr_closure) =
  ["general_star_dance_handler"; "spawn_star"; "act_exit_land_save_dialog"; "act_end_waving_cutscene";
   "act_unlocking_key_door"; "act_unlocking_star_door"; "end_peach_cutscene_spawn_peach"; "bhvSpawnedStar";
   "bhv_spawn_star_no_level_exit"; "bhv_hidden_red_coin_star_init"]%string.
Proof. vm_compute. reflexivity. Qed.

(* 5b (2026-12-24) the water spawners (ObjWorld.water_cut): one live native
   can spawn one, through sParticleTypes; it carries, inside native_res,
   "spawns no water spawner": OPEN *)
Definition in_water (x : ident) : bool := existsb (Pos.eqb x) ObjWorld.water_cut.
Lemma water_spawners_value :
  map string_of_ident (filter (fun f => existsb in_water (closure_of [f])) live_res_natives) = ["bhv_mario_update"]%string.
Proof. vm_compute. reflexivity. Qed.
Lemma water_referrers :
  map string_of_ident (filter (fun x => existsb in_water (refs_of x)) wmotr_closure) = ["sParticleTypes"]%string.
Proof. vm_compute. reflexivity. Qed.

(* 6 (2026-11-25) THE CANNON-UNLOCKED BIT.  Not pinned, and not pinnable:
   the bit (save_file_is_cannon_unlocked: courseStars[course] & 0x80) is
   NOT constant 0 under no-A.  Read off the generated Clight:
   - interaction.check_npc_talk tests m->input & 0x2002 (INPUT_A_PRESSED |
     INPUT_B_PRESSED); mario.update_mario_button_inputs sets 0x2000 from
     B_BUTTON (0x4000) pressed.  So B starts a talk: oInteractStatus :=
     INTERACTED, ACT_WAITING_FOR_DIALOG (0x130A).
   - obj_behaviors.bobomb_buddy_act_idle moves to turn-to-talk on that
     status; bobomb_buddy_act_talk, role 1, calls bobomb_buddy_cannon_dialog,
     whose case 0 calls save_file_set_cannon_unlocked once
     cutscene_object_with_dialog returns non-zero (the dialog closed).
   - ingame_menu.render_dialog_entries advances / closes a dialog on
     gPlayer3Controller->buttonPressed & A_BUTTON (0x8000) OR B_BUTTON
     (0x4000).
   So with the bit set, bhv_cannon_closed_init (bhvCannonClosed word 5, and
   from the loop, word 8, at the opening action's timer 80) spawns a
   bhvCannon slot: create_object starts it at word 0, allocate_object zeroes
   rawData (oAction, oPrevAction, oTimer, oInteractType = 0), and the init
   stores the lid's oHome into its oPos.  The lid's home is a lid position
   (row 3 past word 4: ObjWorld.lid_at_off; inside an update ObjInv.HLk).
   PROVED here: that slot satisfies the cannon's EXISTING pins -- kind_ok,
   act_ok, pin_at (C through cannon_xz_ok at jitter 0, rise step 68:
   lid y = lid y - 340 + 5 * 68; can_pin and can_traj's can0 at word 0) --
   so the bit-set state is inside obj_w's per-slot pins and needs no new
   clause.  OPEN (narrowed, inside native_res): that the real runs of
   bhv_cannon_closed_init / bhv_cannon_closed_loop produce that slot and
   keep the rest of the invariant (the spawn's list / gfx / parent cells,
   HLk, the lid's deactivation). *)
Module LidSpawn.
Import Coqlib Values Memory Globalenvs Clight WMotRLevel WMotRWorld ObjWorld.

Lemma lid_xzy_b : forallb (fun t => match t with (x, y, z) =>
    existsb (fun u => match u with (x', z', s) => (x' =? x) && (z' =? z) && (s =? y + CANNON_SEAT) end)
      wmotr_cannon_xzy end) cannon_lid_xyz = true.
Proof. vm_compute. reflexivity. Qed.

(* a lid position's x / z and y + 350 is a cannon seat entry (rise step 68) *)
Lemma lid_xzy : forall x y z, In (x, y, z) cannon_lid_xyz -> In (x, z, y + CANNON_SEAT) wmotr_cannon_xzy.
Proof.
  intros x y z H. pose proof (proj1 (forallb_forall _ _) lid_xzy_b _ H) as E. cbv beta iota in E.
  apply existsb_exists in E as (((x' & z') & s) & Hin & E).
  apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  apply Z.eqb_eq in E1, E2, E3. subst x' z' s. exact Hin.
Qed.

Lemma lid_y_in : forall x y z, In (x, y, z) cannon_lid_xyz -> In y cannon_lids.
Proof.
  intros x y z H. unfold cannon_lid_xyz in H. unfold cannon_lids.
  apply in_map_iff in H as (o & E & Ho). injection E as _ <- _. exact (in_map m_y _ o Ho).
Qed.

(* a slot running script s runs no other script *)
Lemma runs_other : forall (ge : genv) pool m k s bs o id,
  Genv.find_symbol ge s = Some bs -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr bs o) -> id <> s ->
  runs ge pool m k id = false.
Proof.
  intros ge pool m k s bs o id Hs L N. unfold runs, sym_is. rewrite L.
  destruct (Genv.find_symbol ge id) as [b |] eqn:Hb; [ | reflexivity ].
  apply Pos.eqb_neq. intros <-. apply N. eapply Genv.genv_vars_inj; [ exact Hb | exact Hs ].
Qed.

(* a slot running none of the table's scripts passes the table *)
Lemma tab_at_nr : forall (ge : genv) pool m k,
  (forall r, In r slot_tab -> runs ge pool m k (tr_s r) = false) -> tab_at ge pool m k.
Proof.
  intros ge pool m k H. unfold tab_at. apply forallb_forall. intros r Hr.
  specialize (H r Hr). unfold row_b. unfold runs, sym_is in H.
  destruct (Genv.find_symbol ge (tr_s r)) as [b |]; [ | reflexivity ].
  destruct (ld32 m pool (k * OSZ + O_CMD)) as [[| | | | | b' o] |]; try reflexivity.
  rewrite H. reflexivity.
Qed.

Lemma tab_not_cans : forallb (fun r => negb (Pos.eqb (tr_s r) CANS)) slot_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma poles_not_cans : POLES <> CANS.
Proof. vm_compute. discriminate. Qed.

(* the spawned base: word 0 of bhvCannon, zeroed rawData, at a lid position *)
Lemma lid_spawn_ok : forall (ge : genv) pool m j bc x y z,
  Genv.find_symbol ge CANS = Some bc ->
  ld32 m pool (j * OSZ + O_CMD) = Some (Vptr bc Ptrofs.zero) ->
  Mem.load Mint32 m pool (j * OSZ + O_INTERACT_TYPE) = Some (Vint Int.zero) ->
  can_apt m pool (j * OSZ) Int.zero Int.zero Int.zero ->
  In (x, y, z) cannon_lid_xyz -> can_pos m pool (j * OSZ) x y z ->
  kind_ok pool m j /\ act_ok ge pool m j /\ pin_at ge pool m j.
Proof.
  intros ge pool m j bc x y z Hc Lc Lt Ha Hin Hp.
  pose proof Ha as (La & _ & _). pose proof Hp as (Lx & Ly & Lz).
  split; [ | split ].
  - exists Int.zero. rewrite Int.unsigned_zero. split; [ exact Lt | split; [ unfold wmotr_interact_types; left; reflexivity | ] ].
    unfold INTERACT_POLE, INTERACT_CANNON_BASE. repeat split; intros E; discriminate E.
  - intros bh t Hbt _. exists Int.zero. split; [ exact La | ].
    apply (in_map (fun p => tlen (snd p))) in Hbt. rewrite act_tables_pinned in Hbt. cbn [snd] in Hbt.
    rewrite Int.signed_zero. cbn [In] in Hbt. lia.
  - split; [ | split; [ | split; [ | split ] ] ].
    + intros t Lt'. rewrite Lt in Lt'. injection Lt' as <-. rewrite Int.unsigned_zero.
      unfold INTERACT_POLE, INTERACT_CANNON_BASE. split; [ intros E; discriminate E | split; [ intros E; discriminate E | split; [ | intros E; discriminate E ] ] ].
      intros _ _. exists x, z, (y + CANNON_SEAT), 0. split; [ exact (lid_xzy x y z Hin) | split; [ left; reflexivity | ] ].
      rewrite Z.add_0_r, Z.add_0_r. replace (y + CANNON_SEAT - CANNON_SEAT) with y by lia.
      exact (conj Lx (conj Ly Lz)).
    + intros R. rewrite (runs_other ge pool m j CANS bc Ptrofs.zero POLES Hc Lc poles_not_cans) in R. discriminate R.
    + intros b o Hb L. rewrite Hc in Hb. injection Hb as <-. rewrite Lc in L. injection L as <-.
      left. rewrite Ptrofs.unsigned_zero. split; [ reflexivity | ]. exists y. exact (conj (lid_y_in x y z Hin) Ly).
    + intros b o Hb L. rewrite Hc in Hb. injection Hb as <-. rewrite Lc in L. injection L as <-.
      rewrite Ptrofs.unsigned_zero. exists x, y, z. exact (conj Hin (conj Hp Ha)).
    + apply tab_at_nr. intros r Hr. apply (runs_other ge pool m j CANS bc Ptrofs.zero _ Hc Lc).
      pose proof (proj1 (forallb_forall _ _) tab_not_cans r Hr) as E. cbv beta in E.
      intros Er. rewrite Er, Pos.eqb_refl in E. discriminate E.
Qed.

(* ... stated from the lid: the base's position cells hold a lid home *)
Lemma lid_cannon_ok : forall (ge : genv) pool m k j bc,
  lid_home m pool (k * OSZ) ->
  Mem.load Mfloat32 m pool (j * OSZ + O_POSX) = Mem.load Mfloat32 m pool (k * OSZ + O_HOMEX) ->
  Mem.load Mfloat32 m pool (j * OSZ + O_POSY) = Mem.load Mfloat32 m pool (k * OSZ + O_HOMEY) ->
  Mem.load Mfloat32 m pool (j * OSZ + O_POSZ) = Mem.load Mfloat32 m pool (k * OSZ + O_HOMEZ) ->
  Genv.find_symbol ge CANS = Some bc ->
  ld32 m pool (j * OSZ + O_CMD) = Some (Vptr bc Ptrofs.zero) ->
  Mem.load Mint32 m pool (j * OSZ + O_INTERACT_TYPE) = Some (Vint Int.zero) ->
  can_apt m pool (j * OSZ) Int.zero Int.zero Int.zero ->
  kind_ok pool m j /\ act_ok ge pool m j /\ pin_at ge pool m j.
Proof.
  intros ge pool m k j bc (x & y & z & Hin & Hx & Hy & Hz) Ex Ey Ez Hc Lc Lt Ha.
  apply (lid_spawn_ok ge pool m j bc x y z Hc Lc Lt Ha Hin).
  unfold can_pos. rewrite Ex, Ey, Ez. exact (conj Hx (conj Hy Hz)).
Qed.
End LidSpawn.

(* ---------------------------------------------------------------------- *)
(* 7. Slot table row 4 (C2, 2026-11-25): Mario's object oPosY.  The one   *)
(*    script command that stores an object's oPosY is DROP_TO_FLOOR       *)
(*    (0x1E; SET_FLOAT / ADD_FLOAT / SUM_FLOAT reach only the census      *)
(*    windows, FieldWinCensus, which miss fields 6-8).  No reachable      *)
(*    bhvMario state is a DROP_TO_FLOOR word, so the open residual        *)
(*    BhvStep.dtf_keep asks nothing of row 4 at Mario's slot.  The row's  *)
(*    keeping store is copy_mario_state_to_object, inside native_res at   *)
(*    ("bhvMario", 9, "bhv_mario_update") (special_live_sites_value).     *)
(* ---------------------------------------------------------------------- *)
(* PERF TRAP: stated inline (see BhvStep.chk42_ok) *)
Lemma mario_no_dtf :
  forallb (fun st => implb (opc st =? 30) (negb (Pos.eqb (v_s st) ObjWorld.MARIOS))) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* C9 (2026-11-30): row 4's hitbox cells (hitboxDownOffset @520,
   hitboxHeight @508).  The script commands that store them are
   SET_HITBOX (0x23) and SET_HITBOX_WITH_OFFSET (0x2B), at the CURRENT
   slot.  vm_tab DOES list bhvMario's pre-loop SET_HITBOX(37, 160) (its
   first update); no bhvMario state is SET_HITBOX_WITH_OFFSET, and its
   SET_HITBOX's height half is 160, so the store there is 160.0f (one of
   the row's two values) and leaves hitboxDownOffset alone: the open
   BhvStep.hb_keep asks at Mario's slot only what is true.  The loop's
   keeping store is mario_update_hitbox_and_cap_model (100.0f / 160.0f),
   inside native_res at ("bhvMario", 9, "bhv_mario_update"), the C2
   site. *)
Lemma mario_hb_cmds :
  forallb (fun st => implb (Pos.eqb (v_s st) ObjWorld.MARIOS)
                       (negb (opc st =? 43)
                        && implb (opc st =? 35)
                             (match word_at (v_s st) (v_i st + 1) with
                              | Some z => Z.land z 65535 =? 160
                              | None => false
                              end))) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 8. THE PREMISE PER SITE (2026-11-29, C7).  The capstones' objects rows *)
(*    (ObjRows.rest_keeps) ask native_res only at open_sites: res_sites   *)
(*    minus the dead sites (dead_keep: vacuous, the state is outside   *)
(*    Qfam) and minus done_sites, each PROVED with no hypothesis but the  *)
(*    link, the symbols, sqrtf's memory (TRUST 4.1, the pole's push) and  *)
(*    the step's ghost fact surviving a store into gMarioStates           *)
(*    (NativeDone.done_keep).  native_res_of_open                         *)
(*    rebuilds the full row; res_cover: every state native_res asks at is *)
(*    one of res_sites.                                                   *)
(* ---------------------------------------------------------------------- *)
Definition done_mario : list site :=
  [(ObjWorld.MARIOS, 7%nat, debug._try_print_debug_mario_level_info);
   (ObjWorld.MARIOS, 11%nat, debug._try_do_mario_debug_object_spawn)].
(* 2026-11-30 (C11): the pole's loop native (PoleNative / NativeDone.pole_keep) *)
Definition done_pole : list site :=
  [(ObjWorld.POLES, 9%nat, behavior_actions._bhv_pole_base_loop)].
(* spawn-free, a run of allowed stores (NativeBulk.bulk_keep) *)
Definition idle_sites : list site :=
  map (fun i => (behavior_data._bhvIdleWaterWave, i, behavior_actions._bhv_idle_water_wave_loop)) [8; 12; 15]%nat.
(* they spawn: a run NativeRun's checker accepts (NativeRunTab.run_keep) *)
Definition spawn_sites : list site :=
  [ (behavior_data._bhvLeafParticleSpawner, 2%nat, behavior_actions._bhv_snow_leaf_particle_spawn_init);
    (behavior_data._bhvBreathParticleSpawner, 3%nat, behavior_actions._bhv_water_mist_spawn_loop);
    (behavior_data._bhvDirtParticleSpawner, 3%nat, behavior_actions._bhv_ground_sand_init);
    (behavior_data._bhvSnowParticleSpawner, 2%nat, behavior_actions._bhv_ground_snow_init);
    (behavior_data._bhvMistCircParticleSpawner, 2%nat, behavior_actions._bhv_pound_white_puffs_init);
    (behavior_data._bhvStarKeyCollectionPuffSpawner, 5%nat, obj_behaviors._bhv_star_key_collection_puff_spawner_loop);
    (behavior_data._bhvTriangleParticleSpawner, 5%nat, behavior_actions._bhv_punch_tiny_triangle_init);
    (behavior_data._bhvHorStarParticleSpawner, 5%nat, behavior_actions._bhv_pound_tiny_star_particle_init);
    (behavior_data._bhvVertStarParticleSpawner, 5%nat, behavior_actions._bhv_tiny_star_particles_init);
    (behavior_data._bhvPlungeBubble, 4%nat, behavior_actions._bhv_water_waves_init);
    (behavior_data._bhvSmallWaterWave, 20%nat, behavior_actions._bhv_small_water_wave_loop);
    (behavior_data._bhvGoldenCoinSparkles, 4%nat, behavior_actions._bhv_golden_coin_sparkles_loop);
    (behavior_data._bhvOrangeNumber, 7%nat, obj_behaviors._bhv_orange_number_loop);
    (behavior_data._bhvYellowCoin, 6%nat, behavior_actions._bhv_yellow_coin_loop);
    (behavior_data._bhvWaterDroplet, 4%nat, behavior_actions._bhv_water_droplet_loop) ].
(* bodies the checker takes but for a few statements (NativeOwn.own_keep) *)
Definition own_sites : list site :=
  [ (behavior_data._bhvSparkleSpawn, 3%nat, behavior_actions._bhv_sparkle_spawn_loop);
    (behavior_data._bhvFireParticleSpawner, 7%nat, behavior_actions._bhv_flame_mario_loop) ].
(* and the small particle (NativeOwn2.own2_keep) *)
Definition own2_sites : list site := [ (behavior_data._bhvSmallParticle, 6%nat, behavior_actions._bhv_particle_loop) ].
(* walked statement by statement, one native at a time (NativeObj.obj_keep) *)
Definition obj_sites : list site :=
  [ (behavior_data._bhvObjectBubble, 13%nat, obj_behaviors._bhv_object_bubble_loop);
    (behavior_data._bhvCannon, 12%nat, behavior_actions._bhv_cannon_base_loop);
    (behavior_data._bhvRedCoin, 5%nat, object_helpers._bhv_init_room);
    (behavior_data._bhvRedCoin, 7%nat, obj_behaviors._bhv_red_coin_init);
    (behavior_data._bhvRedCoin, 10%nat, obj_behaviors._bhv_red_coin_loop);
    (behavior_data._bhvHiddenRedCoinStar, 2%nat, obj_behaviors._bhv_hidden_red_coin_star_init);
    (behavior_data._bhvHiddenRedCoinStar, 5%nat, obj_behaviors._bhv_hidden_red_coin_star_loop);
    (behavior_data._bhvYellowCoin, 3%nat, behavior_actions._bhv_yellow_coin_init);
    (behavior_data._bhvCoinFormationSpawn, 4%nat, behavior_actions._bhv_coin_formation_spawn_loop);
    (behavior_data._bhvHidden1UpInPoleTrigger, 6%nat, obj_behaviors._bhv_1up_hidden_in_pole_trigger_loop);
    (behavior_data._bhvCoinFormation, 5%nat, behavior_actions._bhv_coin_formation_loop);
    (behavior_data._bhv1Up, 11%nat, obj_behaviors._bhv_1up_loop);
    (behavior_data._bhvPoleGrabbing, 5%nat, behavior_actions._bhv_pole_init) ].
Definition bulk_sites : list site := idle_sites ++ spawn_sites ++ own_sites ++ own2_sites ++ obj_sites.
Definition done_sites : list site := done_mario ++ done_pole ++ bulk_sites.

Definition open_sites : list site :=
  filter (fun x => match x with (s, i, f) =>
            negb (BhvStep.nsite_in dead_sites s i f || BhvStep.nsite_in done_sites s i f) end) res_sites.

(* 74 = 23 dead + 37 done + 14 open; the Mario and pole ones are live special sites *)
Lemma open_counts :
  (List.length open_sites, map sname done_sites,
   forallb (fun x => existsb (site_eqb x) (filter (fun x => sp (fst (fst x))) live_sites)) (done_mario ++ done_pole))
  = (14%nat, [("bhvMario", 7%nat, "try_print_debug_mario_level_info");
              ("bhvMario", 11%nat, "try_do_mario_debug_object_spawn");
              ("bhvPoleGrabbing", 9%nat, "bhv_pole_base_loop");
              ("bhvIdleWaterWave", 8%nat, "bhv_idle_water_wave_loop");
              ("bhvIdleWaterWave", 12%nat, "bhv_idle_water_wave_loop");
              ("bhvIdleWaterWave", 15%nat, "bhv_idle_water_wave_loop");
              ("bhvLeafParticleSpawner", 2%nat, "bhv_snow_leaf_particle_spawn_init");
              ("bhvBreathParticleSpawner", 3%nat, "bhv_water_mist_spawn_loop");
              ("bhvDirtParticleSpawner", 3%nat, "bhv_ground_sand_init");
              ("bhvSnowParticleSpawner", 2%nat, "bhv_ground_snow_init");
              ("bhvMistCircParticleSpawner", 2%nat, "bhv_pound_white_puffs_init");
              ("bhvStarKeyCollectionPuffSpawner", 5%nat, "bhv_star_key_collection_puff_spawner_loop");
              ("bhvTriangleParticleSpawner", 5%nat, "bhv_punch_tiny_triangle_init");
              ("bhvHorStarParticleSpawner", 5%nat, "bhv_pound_tiny_star_particle_init");
              ("bhvVertStarParticleSpawner", 5%nat, "bhv_tiny_star_particles_init");
              ("bhvPlungeBubble", 4%nat, "bhv_water_waves_init");
              ("bhvSmallWaterWave", 20%nat, "bhv_small_water_wave_loop");
              ("bhvGoldenCoinSparkles", 4%nat, "bhv_golden_coin_sparkles_loop");
              ("bhvOrangeNumber", 7%nat, "bhv_orange_number_loop");
              ("bhvYellowCoin", 6%nat, "bhv_yellow_coin_loop");
              ("bhvWaterDroplet", 4%nat, "bhv_water_droplet_loop");
              ("bhvSparkleSpawn", 3%nat, "bhv_sparkle_spawn_loop");
              ("bhvFireParticleSpawner", 7%nat, "bhv_flame_mario_loop");
              ("bhvSmallParticle", 6%nat, "bhv_particle_loop");
              ("bhvObjectBubble", 13%nat, "bhv_object_bubble_loop");
              ("bhvCannon", 12%nat, "bhv_cannon_base_loop");
              ("bhvRedCoin", 5%nat, "bhv_init_room");
              ("bhvRedCoin", 7%nat, "bhv_red_coin_init");
              ("bhvRedCoin", 10%nat, "bhv_red_coin_loop");
              ("bhvHiddenRedCoinStar", 2%nat, "bhv_hidden_red_coin_star_init");
              ("bhvHiddenRedCoinStar", 5%nat, "bhv_hidden_red_coin_star_loop");
              ("bhvYellowCoin", 3%nat, "bhv_yellow_coin_init");
              ("bhvCoinFormationSpawn", 4%nat, "bhv_coin_formation_spawn_loop");
              ("bhvHidden1UpInPoleTrigger", 6%nat, "bhv_1up_hidden_in_pole_trigger_loop");
              ("bhvCoinFormation", 5%nat, "bhv_coin_formation_loop");
              ("bhv1Up", 11%nat, "bhv_1up_loop");
              ("bhvPoleGrabbing", 5%nat, "bhv_pole_init")]%string, true).
Proof. vm_compute. reflexivity. Qed.

Lemma site_eqb_eq : forall x y, site_eqb x y = true -> x = y.
Proof.
  intros [[s i] f] [[s' i'] f'] H. unfold site_eqb in H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Pos.eqb_eq in H1. apply Nat.eqb_eq in H2. apply Pos.eqb_eq in H3. subst. reflexivity.
Qed.

Lemma sdd_in : forall x l, In x l -> In x (sdd l).
Proof.
  intros x l. induction l as [| a l IH]; intros H; [ destruct H | ].
  cbn [sdd]. destruct (existsb (site_eqb a) l) eqn:E.
  - destruct H as [Ea | H]; [ subst a | exact (IH H) ].
    apply existsb_exists in E as (y & Hy & Ey). apply IH. rewrite (site_eqb_eq x y Ey). exact Hy.
  - destruct H as [<- | H]; [ left; reflexivity | right; exact (IH H) ].
Qed.

Lemma nsite_in_of : forall l s i f, In (s, i, f) l -> BhvStep.nsite_in l s i f = true.
Proof.
  intros l s i f H. unfold BhvStep.nsite_in. apply existsb_exists. exists (s, i, f).
  split; [ exact H | ]. rewrite !Pos.eqb_refl, Nat.eqb_refl. reflexivity.
Qed.

Lemma nsite_in_ex : forall l s i f, BhvStep.nsite_in l s i f = true -> In (s, i, f) l.
Proof.
  intros l s i f H. unfold BhvStep.nsite_in in H. apply existsb_exists in H as ([[s' i'] f'] & Hx & E).
  apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  apply Pos.eqb_eq in E1. apply Nat.eqb_eq in E2. apply Pos.eqb_eq in E3. subst. exact Hx.
Qed.

Lemma nsite_in_app : forall l1 l2 s i f,
  BhvStep.nsite_in (l1 ++ l2) s i f = BhvStep.nsite_in l1 s i f || BhvStep.nsite_in l2 s i f.
Proof. intros l1 l2 s i f. unfold BhvStep.nsite_in. apply existsb_app. Qed.

Lemma res_cover : forall st w fid, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 12 ->
  nth_error (words (v_s st)) (v_i st + 1) = Some (Init_addrof fid Ptrofs.zero) ->
  existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = true \/ BhvStep.has_null fid ObjFrame.self_tab_n = false ->
  In (v_s st, v_i st, fid) res_sites.
Proof.
  intros st w fid Hst Hw Ho Ha Hsp.
  assert (Ec : BhvStep.cn_st st = [fid]).
  { assert (Eo : opc st = 12) by (unfold opc, w0; rewrite Hw; exact Ho).
    unfold BhvStep.cn_st. rewrite Eo, Z.eqb_refl, Ha. reflexivity. }
  assert (Ef : (fun f => sp (v_s st) || negb (BhvStep.has_null f ObjFrame.self_tab_n)) fid = true).
  { cbv beta. unfold sp. destruct Hsp as [E | E]; [ rewrite E; reflexivity | rewrite E, orb_true_r; reflexivity ]. }
  apply (sdd_in (v_s st, v_i st, fid)).
  apply (proj2 (in_flat_map (fun st => map (fun f => (v_s st, v_i st, f))
             (filter (fun f => sp (v_s st) || negb (BhvStep.has_null f ObjFrame.self_tab_n)) (BhvStep.cn_st st)))
             vm_tab (v_s st, v_i st, fid))).
  exists st. split; [ exact Hst | ]. rewrite Ec.
  change (filter (fun f => sp (v_s st) || negb (BhvStep.has_null f ObjFrame.self_tab_n)) [fid])
    with (if (fun f => sp (v_s st) || negb (BhvStep.has_null f ObjFrame.self_tab_n)) fid then [fid] else []).
  cbv beta. rewrite Ef. left. reflexivity.
Qed.

(* the dead sites: the row's Qfam premise is false there *)
Lemma dead_keep : forall lp pool oc bcc INV s0,
  BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam s0) dead_sites.
Proof.
  intros lp pool oc bcc INV s0 m st w fid bfn fd t m1 vres Hn _ _ _ HQ.
  exfalso. apply (dead_site_no_Q s0 st); [ | exact HQ ].
  apply nsite_in_ex in Hn.
  pose proof (proj1 (forallb_forall _ _) dead_sites_dead _ Hn) as Hl. cbv beta in Hl. cbn [fst] in Hl.
  apply negb_true_iff in Hl. exact Hl.
Qed.

(* every res_sites site is dead, done or open (closed vm equation: the
   kernel never unfolds res_sites / open_sites) *)
Lemma res_split : forallb (fun x => match x with (s, i, f) =>
    BhvStep.nsite_in dead_sites s i f || BhvStep.nsite_in open_sites s i f
    || BhvStep.nsite_in done_sites s i f end) res_sites = true.
Proof. vm_compute. reflexivity. Qed.

Theorem native_res_of_open : forall lp pool oc bcc INV s0,
  BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam s0) open_sites ->
  BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam s0) done_sites ->
  BhvStep.native_res lp pool oc bcc INV (ObjFamily.Qfam s0).
Proof.
  intros lp pool oc bcc INV s0 Ho Hd.
  apply (BhvStep.native_res_of_on lp pool oc bcc INV (ObjFamily.Qfam s0) res_sites).
  { intros st w fid Hst Hw Hop Ha Hsp. apply nsite_in_of. exact (res_cover st w fid Hst Hw Hop Ha Hsp). }
  apply (BhvStep.native_res_on_split lp pool oc bcc INV (ObjFamily.Qfam s0) res_sites dead_sites
           (open_sites ++ done_sites)); [ | exact (dead_keep lp pool oc bcc INV s0) | ].
  - intros s i f H. rewrite nsite_in_app.
    pose proof (proj1 (forallb_forall _ _) res_split _ (nsite_in_ex _ _ _ _ H)) as Hs. cbv beta iota in Hs.
    apply orb_true_iff in Hs as [Hs | Hs]; [ apply orb_true_iff in Hs as [Hs | Hs] | ].
    + left. exact Hs.
    + right. rewrite Hs. reflexivity.
    + right. rewrite Hs. apply orb_true_r.
  - apply (BhvStep.native_res_on_split lp pool oc bcc INV (ObjFamily.Qfam s0) (open_sites ++ done_sites)
             open_sites done_sites); [ | exact Ho | exact Hd ].
    intros s i f H. rewrite nsite_in_app in H. apply orb_true_iff in H. exact H.
Qed.
