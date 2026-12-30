(* CouPerm.v -- a whole cur_obj_update keeps every permission of an old block (RenderKeep.k_all_lvl's PM).           *)
(* Everything it calls by name is in the table TB (PermTab.run_kp, one computation); its two calls through a pointer,     *)
(* the script handler and the native, are resolved by SlotUpd / SlotMore's walk of the script, whose stages carry KP m0.  *)
(* For another script: add the call graphs of its natives to TB.                                                           *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight Clightdefs ClightBigstep Memory Maps Globalenvs Events Linking.
From SM64.Generated Require memory spawn_object object_helpers math_util audio_external obj_behaviors behavior_script spawn_sound camera surface_collision graph_node mario_step mario mario_actions_cutscene save_file object_list_processor.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import PermTab.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM ObjWorld.
From SM64.Proofs.WMotRRequiresA Require ObjPhase ObjCensus BhvStep PreKeep FpuFloor SurfXf BuddyCalls SlotUpd SlotMore MarioCouV.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module BX := BhvStep.
Module BS := behavior_script.
Notation fr := SurfXf.fr.

Definition TB : list (Clight.program * list ident) := [(memory.prog, [memory._alloc_display_list; memory._segmented_to_virtual]);
  (spawn_object.prog, [spawn_object._allocate_object; spawn_object._create_object; spawn_object._deallocate_object; spawn_object._snap_object_to_floor; spawn_object._try_allocate_object; spawn_object._unload_object]);
  (object_helpers.prog, [object_helpers._approach_s16_symmetric; object_helpers._bhv_init_room; object_helpers._cur_obj_disable_rendering; object_helpers._cur_obj_enable_rendering; object_helpers._cur_obj_enable_rendering_if_mario_in_room; object_helpers._cur_obj_find_nearest_object_with_behavior; object_helpers._cur_obj_has_behavior; object_helpers._cur_obj_move_xz_using_fvel_and_yaw; object_helpers._cur_obj_move_y_with_terminal_vel; object_helpers._cur_obj_nearest_object_with_behavior; object_helpers._cur_obj_scale; object_helpers._dist_between_objects; object_helpers._find_unimportant_object; object_helpers._get_object_list_from_behavior; object_helpers._is_item_in_array; object_helpers._obj_angle_to_object; object_helpers._obj_apply_scale_to_transform; object_helpers._obj_build_transform_from_pos_and_angle; object_helpers._obj_build_transform_relative_to_parent; object_helpers._obj_copy_angle; object_helpers._obj_copy_pos; object_helpers._obj_copy_pos_and_angle; object_helpers._obj_set_face_angle_to_move_angle; object_helpers._obj_set_throw_matrix_from_transform; object_helpers._spawn_object; object_helpers._spawn_object_at_origin]);
  (math_util.prog, [math_util._atan2_lookup; math_util._atan2s; math_util._mtxf_align_terrain_normal; math_util._mtxf_copy; math_util._mtxf_identity; math_util._mtxf_mul; math_util._mtxf_rotate_zxy_and_translate; math_util._vec3f_copy; math_util._vec3f_cross; math_util._vec3f_normalize; math_util._vec3f_set; math_util._vec3s_copy]);
  (audio_external.prog, [audio_external._begin_background_music_fade; audio_external._play_sound; audio_external._seq_player_fade_to_normal_volume; audio_external._seq_player_fade_to_target_volume; audio_external._stop_sounds_from_source; audio_external._update_background_music_after_sound]);
  (obj_behaviors.prog, [obj_behaviors._bhv_bobomb_buddy_init; obj_behaviors._bhv_bobomb_buddy_loop; obj_behaviors._bobomb_buddy_act_idle; obj_behaviors._bobomb_buddy_act_talk; obj_behaviors._bobomb_buddy_act_turn_to_talk; obj_behaviors._bobomb_buddy_actions; obj_behaviors._bobomb_buddy_cannon_dialog; obj_behaviors._calc_new_obj_vel_and_pos_y; obj_behaviors._calc_new_obj_vel_and_pos_y_underwater; obj_behaviors._calc_obj_friction; obj_behaviors._curr_obj_random_blink; obj_behaviors._is_point_within_radius_of_mario; obj_behaviors._obj_find_wall; obj_behaviors._obj_orient_graph; obj_behaviors._obj_splash; obj_behaviors._obj_update_pos_vel_xz; obj_behaviors._object_step; obj_behaviors._set_object_visibility; obj_behaviors._turn_obj_away_from_steep_floor; obj_behaviors._turn_obj_away_from_surface]);
  (behavior_script.prog, [behavior_script._bhv_cmd_animate; behavior_script._bhv_cmd_begin; behavior_script._bhv_cmd_begin_loop; behavior_script._bhv_cmd_drop_to_floor; behavior_script._bhv_cmd_end_loop; behavior_script._bhv_cmd_load_animations; behavior_script._bhv_cmd_load_collision_data; behavior_script._bhv_cmd_or_int; behavior_script._bhv_cmd_set_float; behavior_script._bhv_cmd_set_hitbox; behavior_script._bhv_cmd_set_home; behavior_script._bhv_cmd_set_int; behavior_script._bhv_cmd_set_interact_type; behavior_script._cur_obj_bhv_stack_pop; behavior_script._cur_obj_bhv_stack_push; behavior_script._obj_update_gfx_pos_and_angle; behavior_script._random_float; behavior_script._random_u16]);
  (spawn_sound.prog, [spawn_sound._cur_obj_play_sound_2]);
  (camera.prog, [camera._cutscene_object; camera._cutscene_object_with_dialog; camera._start_object_cutscene]);
  (surface_collision.prog, [surface_collision._find_floor; surface_collision._find_floor_from_list; surface_collision._find_floor_height; surface_collision._find_wall_collisions; surface_collision._find_wall_collisions_from_list; surface_collision._find_water_level]);
  (graph_node.prog, [graph_node._geo_add_child; graph_node._geo_obj_init; graph_node._geo_obj_init_animation; graph_node._geo_remove_child]);
  (mario_step.prog, [mario_step._get_additive_y_vel_for_jumps]);
  (mario.prog, [mario._mario_facing_downhill; mario._mario_get_floor_class; mario._mario_set_forward_vel; mario._set_mario_action; mario._set_mario_action_airborne; mario._set_mario_action_cutscene; mario._set_mario_action_moving; mario._set_mario_action_submerged; mario._set_mario_y_vel_based_on_fspeed]);
  (mario_actions_cutscene.prog, [mario_actions_cutscene._mario_ready_to_speak; mario_actions_cutscene._set_mario_npc_dialog]);
  (save_file.prog, [save_file._save_file_set_cannon_unlocked])].
Definition IDS : list ident := object_helpers._sqrtf :: flat_map snd TB.
Definition t_ok (p : Clight.program * list ident) : bool :=
  let d := prog_defmap (fst p) in
  forallb (fun id => match d ! id with Some (Gfun (Internal f)) => s_chk IDS (var_names (fn_vars f)) (fn_body f) | _ => false end) (snd p).
Lemma tb_ok : forallb t_ok TB = true.
Proof. vm_compute. reflexivity. Qed.
Lemma post_ok : s_chk IDS [] BX.COU_POST = true.
Proof. vm_compute. reflexivity. Qed.
Lemma hnd_ok : forallb (fun op => match nth_error ObjCensus.cmd_handlers (Z.to_nat op) with Some id => (op =? 12) || inl_id id IDS | None => false end) SlotMore.ops2 = true.
Proof. vm_compute. reflexivity. Qed.

Section TAB.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Definition OK (fd : fundef) : Prop :=
  (exists p id f, In p TB /\ In id (snd p) /\ (prog_defmap (fst p)) ! id = Some (Gfun (Internal f)) /\ fd = Internal f)
  \/ fd = External (EF_external "sqrtf" FpuValue.sqrtf_sig) (tfloat :: nil) tfloat cc_default.
Lemma tb_lo : Forall (fun p => linkorder (fst p) lp) TB.
Proof.
  unfold TB.
  apply Forall_cons; [ exact (linked12_LO_memory lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_spawn_object lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_object_helpers lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_math lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_audio_external lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_obj_behaviors lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_behavior_script lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_spawn_sound lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_camera lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_surf lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_graph_node lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_stp lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_mario lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_cut lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_save lp H12) | ].
  apply Forall_nil.
Qed.
Lemma ent_ok : forall p id, In p TB -> In id (snd p) -> exists f, (prog_defmap (fst p)) ! id = Some (Gfun (Internal f)) /\ s_chk IDS (var_names (fn_vars f)) (fn_body f) = true.
Proof.
  intros p id Ip Ii. pose proof (proj1 (forallb_forall _ _) tb_ok p Ip) as Q. unfold t_ok in Q. cbv zeta in Q.
  pose proof (proj1 (forallb_forall _ _) Q id Ii) as R. cbv beta in R.
  destruct ((prog_defmap (fst p)) ! id) as [ [ [ f | ] | ] | ]; try discriminate R. exists f. exact (conj eq_refl R).
Qed.
Lemma ok_sym : forall id b fd, inl_id id IDS = true -> Genv.find_symbol G id = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> OK fd.
Proof.
  intros id b fd I S F. apply inl_id_In in I. unfold IDS in I. destruct I as [<- | I].
  - right. exact (BuddyCalls.sqrtf_res lp b fd H12 S F).
  - left. apply in_flat_map in I as (p & Ip & Ii). destruct (ent_ok p id Ip Ii) as (f & D & _). exists p, id, f.
    split; [ exact Ip | split; [ exact Ii | split; [ exact D | ] ] ].
    exact (ObjPhase.fun_of lp _ _ _ (proj1 (Forall_forall _ _) tb_lo p Ip) D b fd S F).
Qed.
Lemma ok_run : (forall e le m s t le' m' out, exec_stmt function_entry2 G e le m s t le' m' out ->
     forall lv, (forall x, inl_id x lv = false -> e ! x = None) -> s_chk IDS lv s = true -> KP m m') /\
  (forall m fd vs t m' v, eval_funcall function_entry2 G m fd vs t m' v -> OK fd -> KP m m').
Proof.
  apply (run_kp G IDS OK); [ | | exact ok_sym ].
  - intros f [(p & id & f' & Ip & Ii & D & E) | E]; [ | discriminate E ]. injection E as ->. destruct (ent_ok p id Ip Ii) as (f & D' & C). rewrite D in D'. injection D' as <-. exact C.
  - intros ef ta tr cc [(p & id & f' & _ & _ & _ & E) | E]; [ discriminate E | ]. injection E as -> _ _ _. intros vs m t v m' X. rewrite (Hsq _ _ _ _ _ _ _ X). apply KP_refl.
Qed.
Theorem call_kp : forall id b fd m vs t m' v, inl_id id IDS = true -> Genv.find_symbol G id = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd vs t m' v -> KP m m'.
Proof. intros id b fd m vs t m' v I S F H. exact (proj2 ok_run _ _ _ _ _ _ H (ok_sym id b fd I S F)). Qed.

(* ---- the walk ---- *)
Variables pool bco bcc : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hco : Genv.find_symbol G obj_behaviors._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Notation VM := (BX.vmc G bcc pool oo).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (slot_v pool k0)).
Variable S0 : ident.
Variables IST ISTx : nat -> mem -> Prop.
Hypothesis Icu : forall i m m', BX.PfkN lp pool oo bcc m m' -> IST i m -> IST i m'.
Hypothesis Xpf : forall i m m', BX.PfrN lp pool oo bcc m m' -> ISTx i m -> ISTx i m'.
Hypothesis Xcur : forall i m, ISTx i m -> cur m.
Hypothesis Ibw : forall i m, IST i m -> SlotUpd.BW lp pool bco k0 m.
Hypothesis Tab : forallb (fun st => negb (Pos.eqb (v_s st) S0) || SlotMore.op_b2 S0 st) vm_tab = true.
Notation row P Q := (BX.cmd_row_op lp pool oo bcc (fun st m => P (v_i st) m) (fun st m => Q (v_i st) m) (fun st => v_s st = S0)).
Hypothesis Rows : forall op, row IST ISTx op.
Hypothesis Istep : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  SlotUpd.EFF lp pool k0 S0 (v_i st) w m m1 -> IST (v_i st) m -> if Z.shiftr w 24 =? 9 then ISTx (v_i st') m1 else IST (v_i st') m1.
Hypothesis Inat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = S0 -> word_at S0 (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> IST (v_i s0) m -> nth_error (words S0) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
Hypothesis Nids : forall st w fid, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 = 12 -> nth_error (words S0) (v_i st + 1) = Some (Init_addrof fid Ptrofs.zero) -> inl_id fid IDS = true.
Variable m0 : mem.
Definition IK (i : nat) (m : mem) : Prop := IST i m /\ KP m0 m.
Definition XK (i : nat) (m : mem) : Prop := ISTx i m /\ KP m0 m.
Lemma pb_kp : forall m m', Ple (Mem.nextblock m) (Mem.nextblock m') -> BX.pback m m' -> KP m m'.
Proof. intros m m' N P. split; [ exact N | ]. intros b o k p V. symmetry. exact (P b o k p V). Qed.
Lemma pfr_kp : forall m m', BX.PfrN lp pool oo bcc m m' -> KP m m'.
Proof. intros m m' (U & (P & _)). exact (pb_kp _ _ (Mem.unchanged_on_nextblock _ _ _ U) P). Qed.
Lemma pfk_kp : forall m m', BX.PfkN lp pool oo bcc m m' -> KP m m'.
Proof. intros m m' (U & (P & _)). exact (pb_kp _ _ (Mem.unchanged_on_nextblock _ _ _ U) P). Qed.
Lemma ik_cu : forall i m m', BX.PfkN lp pool oo bcc m m' -> IK i m -> IK i m'.
Proof. intros i m m' R (A & B). split; [ exact (Icu i m m' R A) | exact (KP_trans _ _ _ B (pfk_kp _ _ R)) ]. Qed.
Lemma xk_pf : forall i m m', BX.PfrN lp pool oo bcc m m' -> XK i m -> XK i m'.
Proof. intros i m m' R (A & B). split; [ exact (Xpf i m m' R A) | exact (KP_trans _ _ _ B (pfr_kp _ _ R)) ]. Qed.
Lemma ik_step : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  SlotUpd.EFF lp pool k0 S0 (v_i st) w m m1 -> IK (v_i st) m -> if Z.shiftr w 24 =? 9 then XK (v_i st') m1 else IK (v_i st') m1.
Proof.
  intros st w m m1 l st' I Es Hw Hs Hin X (A & B). pose proof (Istep st w m m1 l st' I Es Hw Hs Hin X A) as R.
  assert (K : KP m m1).
  { unfold SlotUpd.EFF in X. cbv zeta in X.
    destruct X as [(_ & ->) | [(_ & old & _ & S) | [(_ & S) | [(_ & ta & oa & bt & _ & _ & S) | [(_ & f1 & f2 & f3 & a1 & a2 & _ & S1 & _ & S2 & _ & S3) | (O & fid & bfn & fd & t & vr & Hn & Sf & Ff & Ev)]]]]];
      [ apply KP_refl | exact (KP_store _ _ _ _ _ _ S) | exact (KP_store _ _ _ _ _ _ S) | exact (KP_store _ _ _ _ _ _ S)
      | exact (KP_trans _ _ _ (KP_store _ _ _ _ _ _ S1) (KP_trans _ _ _ (KP_store _ _ _ _ _ _ S2) (KP_store _ _ _ _ _ _ S3))) | ].
    exact (call_kp fid bfn fd m [] t m1 vr (Nids st w fid I Es Hw O Hn) Sf Ff Ev). }
  destruct (Z.shiftr w 24 =? 9); exact (conj R (KP_trans _ _ _ B K)).
Qed.
Lemma ik_rows : forall op, row IK XK op.
Proof.
  intros op. destruct (Z.eq_dec op 12) as [-> | N12].
  - exact (SlotUpd.srow12 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IK XK ik_cu (fun i m P => Ibw i m (proj1 P)) ik_step
      (fun s0 w m fid bfn fd t m1 vr A1 A2 A3 A4 P => Inat s0 w m fid bfn fd t m1 vr A1 A2 A3 A4 (proj1 P))).
  - intros m st w id hb fd t m' vr Hst HQ HV (A & B) Hw Ho Hid Hhb Hfd Hev.
    destruct (Rows op m st w id hb fd t m' vr Hst HQ HV A Hw Ho Hid Hhb Hfd Hev) as (l & st' & Hs & Hin & HV' & HI & Hvr).
    assert (Io : In op SlotMore.ops2).
    { pose proof (SlotMore.tab_at2 S0 Tab st Hst HQ) as Q. unfold SlotMore.op_b2 in Q. rewrite Hw, Ho in Q. apply andb_prop in Q as (Q & _). apply existsb_exists in Q as (x & I & E). apply Z.eqb_eq in E. subst x. exact I. }
    pose proof (proj1 (forallb_forall _ _) hnd_ok op Io) as Q. cbv beta in Q. rewrite Hid, (proj2 (Z.eqb_neq op 12) N12) in Q. change (inl_id id IDS = true) in Q.
    pose proof (KP_trans _ _ _ B (call_kp id hb fd m [] t m' vr Q Hhb Hfd Hev)) as K.
    exists l, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split; [ | exact Hvr ] ] ] ].
    unfold BX.INVv in HI |- *. destruct vr as [ | i | | | | ]; try exact (conj HI K). destruct (Int.eq i Int.one); exact (conj HI K).
Qed.
Theorem cou_kp : forall t m' vr st, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  In st vm_tab -> v_s st = S0 -> BX.Vo lp pool oo m0 st -> cur m0 -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) ->
  (forall m, fr (SlotUpd.PRg pool k0) m0 m -> SlotUpd.act_kept pool k0 m0 m -> IST (v_i st) m) -> KP m0 m'.
Proof.
  intros t m' vr st H Hst HQ HV Lc gv I0.
  destruct (MarioCouV.slot_run_n lp H12 Hsq pool bco bcc Hp Hco Hcc k0 Hk0 S0 IK XK ik_cu xk_pf (fun i m P => Xcur i m (proj1 P)) (fun i m P => Ibw i m (proj1 P))
    (SlotMore.tab_s2 S0 Tab) ik_rows m0 t m' vr st H Hst HQ HV Lc gv) as (st' & bF & le & m3 & t3 & le3 & m6 & out & _ & _ & X3 & _ & XT & NF & RF & _).
  - intros m R Ak (g1 & (N1 & U1 & (P1 & _)) & (U2 & (P2 & _) & N2)). split; [ exact (I0 m R Ak) | ].
    apply (KP_trans _ g1); apply pb_kp; [ rewrite N2; apply Ple_refl | exact P2 | exact (Mem.unchanged_on_nextblock _ _ _ U1) | exact P1 ].
  - pose proof (KP_trans _ _ _ (proj2 X3) (proj1 ok_run _ _ _ _ _ _ _ _ XT [] (fun x _ => PTree.gempty _ x) post_ok)) as (N6 & P6).
    destruct RF as (N7 & U7). split; [ exact (Ple_trans _ _ _ N6 N7) | ]. intros b o k p V.
    assert (V6 : Mem.valid_block m6 b) by exact (Plt_Ple_trans _ _ _ V N6).
    rewrite (P6 b o k p V). apply (Mem.unchanged_on_perm _ _ _ U7 b o k p); [ split; [ exact V6 | intros ->; exact (NF V) ] | exact V6 ].
Qed.
End TAB.
