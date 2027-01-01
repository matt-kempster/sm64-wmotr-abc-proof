(* ===================================================================== *)
(* LinkWalk (GOAL 2, toward ObjStep.ter_ctr_row): the walk for    *)
(* bodies that SPAWN, carrying the object lists.                            *)
(*   LInv       what every spawn needs: rings, free list, graph links,      *)
(*              gObjectLists, the audio facts (an eviction), the spawned    *)
(*              scripts' first words, TABS; the running slot is in a list   *)
(*              other than 12 (an eviction spares it) and its respawn cells *)
(*              are obj_w's (ow_resp)                                       *)
(*   LRel       every block under nb0 but skipl's globals (random state,    *)
(*              mist table, the lists, the sound state, the pool) is        *)
(*              unchanged, and so are the running slot's type, respawn      *)
(*              cells and collisionData                                     *)
(*   spawn_leaf spawn_object_at_origin keeps both (ObjOrigin.origin_real,   *)
(*              pool full or not) and returns a slot                        *)
(*   l_mutual   a body the check l_fun accepts keeps both                   *)
(* No load-closed set: a store goes to a local, an allowed global, or a     *)
(* slot (running or spawned) off its link cells.                            *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool Permutation.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require obj_behaviors behavior_actions object_helpers object_list_processor area math_util behavior_data behavior_script surface_load level_update memory buffers save_file.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs Require MtxfBody ObjHelpersBodies PrintBodies MathGeomGated CensusV2 SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjCreate ObjMake ObjOrigin ObjRing FullPool UnloadObj UnloadOw SpawnOw
  FfWorld AudioInv LsContract BhvVM SpawnNv.
From SM64.Proofs.WMotRRequiresA Require Import TabDef.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module BO := behavior_actions.
Module BD := behavior_data.
Module OLP := object_list_processor.

(* ---------------------------------------------------------------------- *)
(* 1. The check.                                                            *)
(* ---------------------------------------------------------------------- *)
(* an argument: ObjSelf's kinds (KFresh: any slot), a listed script, the
   address of global g, the number n, a 64-byte matrix of a slot *)
Inductive ak := AK (k : skind) | AB | AG (g : ident) | AI (n : int) | AM.
Definition atab := list (ident * list ak).
Definition a_find (f : ident) (t : atab) : option (list ak) := option_map snd (find (fun e => Pos.eqb (fst e) f) t).
Definition kc_find (t : ident) (kc : list (ident * int)) : option int := option_map snd (find (fun e => Pos.eqb (fst e) t) kc).

(* type, graph links, ring links, respawnInfoType, collisionData, respawnInfo,
   the script cursor and stack, behavior and parentObj: never stored to *)
Definition XL : list (Z * Z) := [(0, 2); (4, 20); (96, 104); (502, 504); (536, 540); (604, 608); (460, 500); (524, 528); (104, 108)].
(* gRedCoinsCollected: the HUD count the hidden star stores each frame *)
(* sObjFloor: object_step's out-cell *)
(* gMarioShotFromCannon: the cannon's action 1; no invariant reads it *)
Definition al4 : list ident := allow_n ++ [BO._sMistParticles; obj_behaviors._gRedCoinsCollected; obj_behaviors._sObjFloor; BO._gMarioShotFromCannon].
(* sMistParticles may be written but for byte 2, the model id (mst): its block is not in al4s, so no pointer of the walk reaches it *)
Definition MISTP : ident := BO._sMistParticles.
Definition al4s : list ident := allow_n ++ [obj_behaviors._gRedCoinsCollected; obj_behaviors._sObjFloor; BO._gMarioShotFromCannon].
Definition XA4 : option (list ident) := Some al4s.
Definition mst (ce : composite_env) (lv : list ident) (l : expr) : bool :=
  match l with
  | Efield (Evar x (Tstruct s a)) f ty => Pos.eqb x MISTP && negb (mem_i x lv) &&
      match access_mode ty, fld_off ce (Evar x (Tstruct s a)) f (Some 0) with
      | By_value ch, Some d => (0 <=? d) && (d + size_chunk ch <=? 20) && ((d + size_chunk ch <=? 2) || (3 <=? d)) | _, _ => false end
  | _ => false
  end.

(* number parameters read as constants *)
Fixpoint sub (kc : list (ident * int)) (a : expr) : expr :=
  match a with
  | Etempvar t ty => match kc_find t kc with Some n => Econst_int n ty | None => a end
  | Ederef a1 ty => Ederef (sub kc a1) ty
  | Eaddrof a1 ty => Eaddrof (sub kc a1) ty
  | Eunop op a1 ty => Eunop op (sub kc a1) ty
  | Ebinop op a1 a2 ty =>
      match op, sub kc a1, sub kc a2, ty with
      | Oadd, Econst_int k1 (Tint I16 Signed _), Econst_int k2 (Tint I32 Signed _), Tint I32 Signed _ => Econst_int (Int.add k1 k2) ty
      | _, _, _, _ => Ebinop op (sub kc a1) (sub kc a2) ty
      end
  | Ecast a1 ty => Ecast (sub kc a1) ty
  | Efield a1 f ty => Efield (sub kc a1) f ty
  | _ => a
  end.
Definition ptr_ty (ty : type) : bool := match ty with Tpointer _ _ => true | _ => false end.
Definition arr_ty (ty : type) : bool := match ty with Tarray _ _ _ => true | _ => false end.
Definition int_to (ty : type) (n : int) : bool :=
  match ty with Tint sz sg _ => Int.eq (cast_int_int sz sg n) n && match sz with IBool => false | _ => true end | _ => false end.
Definition i32_ty (ty : type) : bool := match ty with Tint I32 _ _ => true | _ => false end.

Section CHK.
  Variable bs : list ident.
  Variable ce : composite_env.
  Variable tab : atab.
  Variable rft : list ident.
  Variables (ss sn : list ident) (sf : list ident * list ident) (sb : list ident) (kc : list (ident * int)) (lv : list ident).
  Definition ak_ok (k : ak) (ty : type) (a : expr) : bool :=
    match k with
    | AK KMat => false
    | AK k => karg_ok XA4 XL ce OSZ lv ss sn sf k a
    | AB => ptr_ty ty && match a with
        | Evar s (Tarray _ _ _) => mem_i s bs && negb (mem_i s lv)
        | Etempvar t (Tpointer _ _) => mem_i t sb | _ => false end
    | AG g => ptr_ty ty && match a with Evar x (Tarray _ _ _) | Eaddrof (Evar x _) _ => Pos.eqb x g && negb (mem_i x lv) | _ => false end
    | AI n => i32_ty (typeof a) && int_to ty n && match cint a with Some k => Int.eq k n | None => false end
    | AM => match pad ce (ss ++ fst sf) a with Some d => (0 <=? d) && (d + 64 <=? OSZ) && negb (hits XL d 64) | None => false end
    end.
  Fixpoint l_args (ks : list ak) (tys : list type) (al : list expr) : bool :=
    match ks, tys, al with
    | [], [], [] => true
    | k :: ks', ty :: tys', a :: al' => ak_ok k ty a && l_args ks' tys' al'
    | _, _, _ => false
    end.
  Definition l_free (id : ident) : bool := negb (mem_i id sb) && match kc_find id kc with None => true | Some _ => false end.
  Definition l_set (id : ident) (a : expr) : bool := l_free id && st_set XA4 ss sn sf lv id (sub kc a).
  Definition l_store (l r : expr) : bool := st_store XA4 XL ce lv ss sn sf OSZ (sub kc l) r || mst ce lv (sub kc l).
  Definition l_call (optid : option ident) (a : expr) (al : list expr) : bool :=
    match a with
    | Evar f (Tfunction tys _ _) =>
        negb (mem_i f lv) &&
        match a_find f tab with Some ks => l_args ks tys (map (sub kc) al) | None => false end
        && match optid with Some t => (negb (mem_i t (fst sf)) || mem_i f rft) && negb (mem_i t (snd sf)) | None => true end
    | _ => false
    end
    && match optid with Some t => l_free t && negb (mem_i t ss) && negb (mem_i t sn) | None => true end.
  Definition l_ret (rf : bool) (a : expr) : bool := negb rf || selfv (fst sf) (sub kc a) || selfv ss (sub kc a).
  Definition l_chk (rf : bool) (s : statement) : bool := SpawnBodies.sw_chk l_set l_store l_call (l_ret rf) s.
End CHK.

Definition proj (k : ak) : skind := match k with AK k => k | _ => KAny end.
Definition sel {A} (h : ak -> option A) (ps : list ident) (ks : list ak) : list (ident * A) :=
  flat_map (fun c => match h (snd c) with Some x => [(fst c, x)] | None => [] end) (combine ps ks).
Definition is_ab (k : ak) : option unit := match k with AB => Some tt | _ => None end.
Definition is_ai (k : ak) : option int := match k with AI n => Some n | _ => None end.
Fixpoint l_params (sb : list ident) (kc : list (ident * int)) (ps : list ident) (ks : list ak) : bool :=
  match ps, ks with
  | [], [] => true
  | p :: ps', k :: ks' =>
      (negb (mem_i p sb) || match k with AB => true | _ => false end)
      && match kc_find p kc with None => true | Some n => match k with AI n' => Int.eq n n' | _ => false end end
      && l_params sb kc ps' ks'
  | _, _ => false
  end.
Definition l_fun (bs : list ident) (ce : composite_env) (tab : atab) (rft : list ident) (rf : bool) (ks : list ak) (f : Clight.function) : bool :=
  let sk := map proj ks in
  let ps := map fst (fn_params f) in
  let '(ss, sn) := sets_of XA4 sk f in
  let sf := (fresh_of rft ss sk f, kind_params KCel ps sk) in
  let sb := map fst (sel is_ab ps ks) in
  let kc := sel is_ai ps ks in
  l_chk bs ce tab rft ss sn sf sb kc (map fst (fn_vars f)) rf (fn_body f)
  && params_ok ss sn sf ps sk && l_params sb kc ps ks
  && forallb (fun t => l_free sb kc (fst t)) (fn_temps f).

(* ---------------------------------------------------------------------- *)
(* 2. The table.                                                            *)
(* ---------------------------------------------------------------------- *)
(* the scripts the walked bodies spawn: their words are in OW.scr_ok, and
   the first word names a list other than 4, 5, 10 *)
Definition sp_scr (s : ident) : bool :=
  match BhvVM.words s with
  | Init_int32 w :: _ => let l := ObjMake.bhv_list w in (l <? 13) && negb (l =? 4) && negb (l =? 5) && negb (l =? 10)
  | _ => false end.
Definition bset : list ident := [BD._bhvBreakBoxTriangle; BD._bhvRotatingExclamationMark; BD._bhvWhitePuffExplosion; BD._bhvCannon; BD._bhvSoundSpawner;
  BD._bhvCoinFormationSpawn; BD._bhvWingCap; BD._bhvMetalCap; BD._bhvVanishCap; BD._bhvKoopaShell; BD._bhvSingleCoinGetsSpawned; BD._bhvThreeCoinsSpawn;
  BD._bhvTenCoinsSpawn; BD._bhv1UpWalking; BD._bhv1UpRunningAway; BD._bhvSpawnedStar;
  (* the other objects' natives (OtherTab) *)
  BD._bhvObjectWaterSplash; BD._bhvGoldenCoinSparkles; BD._bhvWallTinyStarParticle; BD._bhvWaterDropletSplash; BD._bhvCoinSparkles;
  BD._bhvBubbleSplash; BD._bhvPoundTinyStarParticle; BD._bhvPunchTinyTriangle; BD._bhvHidden1UpInPole; BD._bhvHidden1UpInPoleTrigger;
  (* by the script command 28, and by Mario's particle spawners *)
  BD._bhvWhitePuff1; BD._bhvWhitePuff2; BD._bhvCannonBarrel; BD._bhvBlackSmokeMario; BD._bhvWaterMist; BD._bhvTreeSnow; BD._bhvTreeLeaf; BD._bhvSparkle;
  (* by the coins, the 1-ups and object_step *)
  BD._bhvSparkleSpawn; BD._bhvObjectBubble; BD._bhvOrangeNumber; BD._bhvObjectWaterWave;
  (* by the hidden red coin star *)
  BD._bhvRedCoinStarMarker;
  (* the rows of sParticleTypes (bhv_mario_update) *)
  BD._bhvMistParticleSpawner; BD._bhvVertStarParticleSpawner; BD._bhvHorStarParticleSpawner; BD._bhvSparkleParticleSpawner; BD._bhvBubbleParticleSpawner;
  BD._bhvIdleWaterWave; BD._bhvWaveTrail; BD._bhvFireParticleSpawner; BD._bhvShallowWaterWave; BD._bhvShallowWaterSplash; BD._bhvLeafParticleSpawner;
  BD._bhvSnowParticleSpawner; BD._bhvBreathParticleSpawner; BD._bhvDirtParticleSpawner; BD._bhvMistCircParticleSpawner; BD._bhvTriangleParticleSpawner;
  BD._bhvWaterSplash; BD._bhvPlungeBubble;
  (* by the plunge bubble, and by the water splash (SplashNat) *)
  BD._bhvSmallParticle; BD._bhvWaterDroplet].
Lemma bset_ok : forallb (fun s => sp_scr s && existsb (Pos.eqb s) (map BhvVM.v_s BhvVM.vm_tab)) bset = true.
Proof. vm_compute. reflexivity. Qed.

Local Notation NUM n := (AI (Int.repr n)).
Definition any : ak := AK KAny.
Definition fr1 : ak := AK KFresh.
(* the leaves: proved by hand *)
Definition l_leaves : atab :=
  [(SPAWN, [any; any; any; AB]); (math_util._sqrtf, [any]);
   (math_util._mtxf_rotate_zxy_and_translate, [AM; any; any])].
Definition ltab : list (ident * nat * list ak) := [
  (math_util._mtxf_identity, 13, [AK KNp]); (BO._save_file_get_flags, 19, []);
  (Ctypesdefs.ident_of_string "save_file_is_cannon_unlocked", 19, []);
  (object_helpers._obj_set_parent_relative_pos, 21, [fr1; any; any; any]);
  (object_helpers._obj_copy_pos, 21, [fr1; any]); (object_helpers._obj_copy_angle, 21, [fr1; any]);
  (object_helpers._obj_scale_xyz, 21, [fr1; any; any; any]); (object_helpers._obj_scale, 21, [fr1; any]);
  (object_helpers._cur_obj_scale, 21, [any]); (object_helpers._cur_obj_unhide, 21, []); (object_helpers._cur_obj_hide, 21, []);
  (object_helpers._cur_obj_set_model, 21, [any]); (object_helpers._obj_mark_for_deletion, 21, [fr1]);
  (object_helpers._cur_obj_become_intangible, 21, []); (object_helpers._cur_obj_become_tangible, 21, []);
  (object_helpers._cur_obj_within_12k_bounds, 21, []);
  (BO._play_sound, 39, [any; any]); (object_helpers._random_u16, 42, []); (object_helpers._random_float, 42, []);
  (object_helpers._obj_copy_pos_and_angle, 21, [fr1; any]);
  (BO._cur_obj_play_sound_2, 46, [any]); (object_helpers._random_f32_around_zero, 21, [any]);
  (object_helpers._spawn_object, 21, [any; any; AB]);
  (BO._spawn_triangle_break_particles, 9, [any; any; any; any]);
  (BO._exclamation_box_act_1, 9, []); (object_helpers._cur_obj_spawn_particles, 21, [any]);
  (Ctypesdefs.ident_of_string "bhv_cannon_closed_init", 43, []); (BO._create_sound_spawner, 46, [any]);
  (BO._spawn_mist_particles_variable, 9, [any; any; any]);
  (Ctypesdefs.ident_of_string "cannon_door_act_opening", 43, []); (Ctypesdefs.ident_of_string "bhv_cannon_closed_loop", 43, []);
  (object_helpers._obj_translate_local, 21, [fr1; NUM 6; NUM 44]);
  (object_helpers._obj_build_transform_from_pos_and_angle, 21, [fr1; any; any]);
  (object_helpers._obj_build_relative_transform, 21, [fr1]);
  (object_helpers._spawn_object_relative, 21, [any; any; any; any; any; any; AB]);
  (BO._spawn_coin_in_formation, 9, [any; any]); (BO._bhv_coin_formation_init, 9, [])
]%string%nat.
Definition ltab_of : atab := map (fun c => let '(g, _, ks) := c in (g, ks)) ltab ++ l_leaves.
Definition lrft : list ident := [SPAWN; object_helpers._spawn_object; object_helpers._spawn_object_relative].
Definition l_ent_ok (tab : atab) (c : ident * nat * list ak) : bool :=
  let '(fid, i, ks) := c in
  match s_body fid i with Some (ce, f) => l_fun bset ce tab lrft (mem_i fid lrft) ks f | None => false end.
Lemma ltab_ok : forallb (l_ent_ok ltab_of) ltab = true.
Proof. vm_compute. reflexivity. Qed.

(* the running slot's type, respawn cells, collisionData, script cursor and stack, parentObj (not behavior: a coin sets
   its own, SetBhv) *)
Definition RSL : list (Z * Z) := [(0, 2); (502, 504); (536, 540); (604, 608); (460, 500); (104, 108)].

(* globals the script loop and a surface load write, and no invariant reads *)
Definition vmg : list ident := [behavior_script._gCurBhvCommand; surface_load._gDynamicSurfacePartition;
  surface_load._gSurfaceNodesAllocated; surface_load._gSurfacesAllocated].

(* and globals no clause of LInv reads: a leaf of the other objects' walk (SpawnWalk) may write them *)
Definition vmw : list ident := vmg ++ [level_update._gMarioStates; memory._gGfxPoolEnd; buffers._gGfxPools; save_file._gSaveBuffer].
(* cells of a kept global that such a leaf writes and clause H does not read: gMarioStates[0].numLives (a 1-up) *)
Definition xcs : list (ident * Z * Z) := [(level_update._gMarioStates, 173, 174)].
(* and whole globals: the display-list pool and its end pointer (obj_orient_graph takes a matrix there; OrientLeaf) *)
Definition xgl : list ident := [memory._gGfxPoolEnd; buffers._gGfxPools].
Definition xcb (ge : genv) (b : block) (z : Z) : Prop := (exists g lo hi, In (g, lo, hi) xcs /\ Genv.find_symbol ge g = Some b /\ lo <= z < hi)
  \/ exists g, In g xgl /\ Genv.find_symbol ge g = Some b.
Definition nx (id : ident) (lo hi : Z) : bool := forallb (fun c : ident * Z * Z => let '(g, a, b) := c in negb (Pos.eqb g id) || (hi <=? a) || (b <=? lo)) xcs && negb (mem_i id xgl).
Definition nxi (id : ident) : bool := forallb (fun c : ident * Z * Z => negb (Pos.eqb (fst (fst c)) id)) xcs && negb (mem_i id xgl).
Lemma nxi_ok : forall id lo hi, nxi id = true -> nx id lo hi = true.
Proof.
  intros id lo hi H. unfold nxi in H. apply andb_prop in H as (H & X). unfold nx. rewrite X, andb_true_r. apply forallb_forall. intros ((g & a) & b) I. pose proof (proj1 (forallb_forall _ _) H _ I) as Q. cbv beta in Q. cbn [fst] in Q. rewrite Q. reflexivity.
Qed.
Lemma nx_ok : forall (ge : genv) id b lo hi, Genv.find_symbol ge id = Some b -> nx id lo hi = true -> forall i, lo <= i < hi -> ~ xcb ge b i.
Proof.
  intros ge id b lo hi S H i Hi X. unfold nx in H. apply andb_prop in H as (H & NX). destruct X as [(g & a & c & I & Sg & Hz) | (g & I & Sg)]; pose proof (Genv.genv_vars_inj ge _ _ S Sg) as E; subst g.
  2:{ apply negb_true_iff in NX. apply mem_i_in in I. congruence. }
  pose proof (proj1 (forallb_forall _ _) H _ I) as Q. cbv beta iota in Q. rewrite Pos.eqb_refl in Q. cbn [negb orb] in Q.
  apply orb_true_iff in Q as [Q | Q]; apply Z.leb_le in Q; lia.
Qed.

(* what the walk's frame says nothing about: the allowed globals, the pool,
   the lists, the sound state *)
Definition skipl : list ident := al4 ++ [POOL; OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode] ++ UnloadObj.ws_u.

(* ---------------------------------------------------------------------- *)
(* 3. Soundness.                                                            *)
(* ---------------------------------------------------------------------- *)
(* the lists the running slot may be on: those under this.  12, but for the one body that spawns from list 12
   (SparkNat: it looks at the free list first, so nothing is evicted) *)
Definition RLim : Type := nat.
Existing Class RLim.
Global Instance rl12 : RLim | 100 := 12%nat.
Section SOUND.
  Context {LM : RLim}.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Notation oc := (Ptrofs.repr (k0 * OW.OSZ)).
  (* blocks under nb0 other than skipl's globals (the surface pools too) are kept *)
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Notation NB := nb0.
  Notation PB' := (PB XA4 G NB pool gB).
  Notation TI' := (TI XA4 G NB pool gB oc).
  Notation EI' := (EI XA4 G NB pool gB).
  Notation CVv' := (CVv XA4 XL G NB pool gB oc OSZ).

  Lemma g_lt : forall g b, Genv.find_symbol G g = Some b -> Plt b nb0.
  Proof. intros g b S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Hnb0). Qed.
  Lemma ne_g : forall x y b c, Genv.find_symbol G x = Some b -> Genv.find_symbol G y = Some c -> Pos.eqb x y = false -> b <> c.
  Proof. intros x y b c A B E. apply Pos.eqb_neq in E. exact (Genv.global_addresses_distinct G E A B). Qed.

  Definition SLO (o : ptrofs) : Prop := exists j, 0 <= j < OW.NSLOT /\ o = Ptrofs.repr (j * OW.OSZ).
  Definition slotv (v : val) : Prop := forall b o, v = Vptr b o -> b = pool /\ SLO o.
  Definition BV (v : val) : Prop := exists s b, In s bset /\ Genv.find_symbol G s = Some b /\ v = Vptr b Ptrofs.zero.
  Definition LK (z : Z) : Prop := exists j r, 0 <= j < OW.NSLOT /\ In r XL /\ j * OW.OSZ + fst r <= z < j * OW.OSZ + snd r.
  Definition MO (b : block) (z : Z) : Prop := Genv.find_symbol G MISTP = Some b /\ z <> 2.
  Definition DFP (b : block) (z : Z) : Prop := (PB' b /\ ~ MO b z) \/ (b = pool /\ LK z).
  Notation DFR := (Mem.unchanged_on DFP).
  Definition GK (b : block) (z : Z) : Prop := Plt b nb0 /\ forall g, mem_i g skipl = true -> Genv.find_symbol G g = Some b -> g = MISTP /\ z = 2.
  (* the running slot's RSL cells *)
  Definition RSC (b : block) (z : Z) : Prop := b = pool /\ exists r, In r RSL /\
    k0 * OW.OSZ + fst r <= z < k0 * OW.OSZ + snd r.
  Definition LRel (m m' : mem) : Prop := Mem.unchanged_on (fun b z => GK b z \/ RSC b z) m m'.

  Record LInv (m : mem) : Prop := {
    i_nb : Ple NB (Mem.nextblock m);
    i_co : Mem.load Mint32 m gB 0 = Some (Vptr pool oc);
    i_go : Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero);
    i_ls : exists rs fs, OW.rings m pool la = Some rs /\ OW.free_list m pool fl = Some fs /\ NoDup (concat rs ++ fs)
             /\ exists i, (i < LM)%nat /\ In k0 (nth i rs []);
    i_rs : OW.resp_ok G pool m k0;
    i_gf : OW.gfx_ok G pool m;
    i_au : FfWorld.aud_w G m;
    i_sc : forall s b, In s bset -> Genv.find_symbol G s = Some b -> exists w, Mem.load Mint32 m b 0 = Some (Vint w)
             /\ ObjMake.bhv_list w < 13 /\ ObjMake.bhv_list w <> 4 /\ ObjMake.bhv_list w <> 5 /\ ObjMake.bhv_list w <> 10;
    i_tb : TABS G m }.

  Lemma g_valid : forall m g b, Ple NB (Mem.nextblock m) -> Genv.find_symbol G g = Some b -> Mem.valid_block m b.
  Proof. intros m g b H S. exact (Plt_Ple_trans _ _ _ (g_lt _ _ S) H). Qed.

  Lemma lk_off : forall j d n z, 0 <= j < OW.NSLOT -> 0 <= d -> d + n <= OW.OSZ -> hits XL d n = false ->
    j * OW.OSZ + d <= z < j * OW.OSZ + d + n -> ~ LK z.
  Proof.
    intros j d n z Hj Hd Hn Hh Hz (j' & r & Hj' & Hr & Hz').
    assert (Rr : 0 <= fst r /\ snd r <= OW.OSZ).
    { change OW.OSZ with 608. cbn [XL In] in Hr. repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd]; lia | ]). destruct Hr. }
    change OW.OSZ with 608 in *. assert (j = j') by lia. subst j'.
    apply (hits_sound XL d n r (z - j * 608) Hh Hr); lia.
  Qed.
  Lemma slo_off : forall o0 d, SLO o0 -> 0 <= d <= OW.OSZ -> exists j, 0 <= j < OW.NSLOT /\
    Ptrofs.unsigned (Ptrofs.add o0 (Ptrofs.repr d)) = j * OW.OSZ + d.
  Proof.
    intros o0 d (j & Hj & ->) Hd. exists j. split; [ exact Hj | ]. change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *.
    assert (E : Ptrofs.unsigned (Ptrofs.repr (j * 608)) = j * 608)
      by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
    rewrite Ptrofs.add_unsigned, E. rewrite (Ptrofs.unsigned_repr d) by (change Ptrofs.max_unsigned with 4294967295; lia).
    apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia.
  Qed.
  Lemma pool_PB : ~ PB' pool.
  Proof. exact (pool_not_PB XA4 G NB pool gB Hp HgB). Qed.

  Lemma mem_i_app : forall x l1 l2, mem_i x (l1 ++ l2) = mem_i x l1 || mem_i x l2.
  Proof. intros x l1 l2. unfold mem_i. apply existsb_app. Qed.
  Lemma al4s_in : forall x, In x al4s -> mem_i x al4 = true /\ x <> MISTP.
  Proof.
    intros x H. split.
    - apply mem_i_in. unfold al4s in H. unfold al4. apply in_app_or in H as [H | H]; apply in_or_app; [ left; exact H | right; right; exact H ].
    - intros ->. apply mem_i_in in H. discriminate H.
  Qed.
  Lemma pb_glob : forall g b, Genv.find_symbol G g = Some b -> mem_i g al4 = false -> Pos.eqb g POOL = false -> forall {z}, PB' b /\ ~ MO b z.
  Proof.
    intros g b S E1 E2 z. split.
    - right. cbn [XA4]. split; [ exact (ne_g _ _ _ _ S Hp E2) | split; [ exact (g_lt _ _ S) | ] ].
      intros (x & Hx & Sx). assert (E : x = g) by (eapply Genv.genv_vars_inj; eassumption). subst x. rewrite (proj1 (al4s_in _ Hx)) in E1. discriminate E1.
    - intros (Sm & _). assert (E : g = MISTP) by (eapply Genv.genv_vars_inj; eassumption). subst g. discriminate E1.
  Qed.
  Lemma gk_glob : forall g b z, Genv.find_symbol G g = Some b -> mem_i g skipl = false -> GK b z.
  Proof.
    intros g b z S E. split; [ exact (g_lt _ _ S) | ]. intros x Hx Sx. assert (Q : x = g) by (eapply Genv.genv_vars_inj; eassumption).
    subst x. congruence.
  Qed.
  Lemma gk_ne : forall b z, GK b z -> forall g, mem_i g skipl = true -> Pos.eqb g MISTP = false -> Genv.find_symbol G g <> Some b.
  Proof. intros b z (_ & N) g Hg E S. apply Pos.eqb_neq in E. exact (E (proj1 (N g Hg S))). Qed.
  Lemma gk_mist : forall b, Genv.find_symbol G MISTP = Some b -> GK b 2.
  Proof.
    intros b S. split; [ exact (g_lt _ _ S) | ]. intros g _ Sg. split; [ eapply Genv.genv_vars_inj; eassumption | reflexivity ].
  Qed.
  Lemma skip_l : forall g l1 l2 l3, skipl = l1 ++ l2 ++ l3 -> In g l2 -> mem_i g skipl = true.
  Proof. intros g l1 l2 l3 E H. rewrite E. apply mem_i_in. apply in_or_app. right. apply in_or_app. left. exact H. Qed.
  Lemma rsc_dfp : forall b z, RSC b z -> DFP b z.
  Proof.
    intros b z (-> & r & Hr & Hz). right. split; [ reflexivity | ]. exists k0, r. split; [ exact Hk0 | split; [ | exact Hz ] ].
    cbn [RSL In] in Hr. cbn [XL In]. tauto.
  Qed.
  Lemma gk_dfp : forall b z, GK b z \/ RSC b z -> DFP b z.
  Proof.
    intros b z [K | H]; [ | exact (rsc_dfp b z H) ]. left. split.
    - right. cbn [XA4]. split; [ intros ->; exact (gk_ne _ _ K POOL eq_refl eq_refl Hp) | split; [ exact (proj1 K) | ] ].
      intros (x & Hx & Sx). destruct (al4s_in x Hx) as (I & Ne). apply (gk_ne _ _ K x); [ | apply Pos.eqb_neq; exact Ne | exact Sx ].
      unfold skipl. rewrite mem_i_app, I. reflexivity.
    - intros (Sm & Nz). exact (Nz (proj2 (proj2 K MISTP eq_refl Sm))).
  Qed.

  Lemma mo_pool : forall z, ~ MO pool z.
  Proof. intros z (S & _). exact (ne_g _ _ _ _ Hp S eq_refl eq_refl). Qed.
  Lemma mst_store : forall ce, cext G ce -> forall lv e le m, EI' lv e -> forall l loc ofs bf v m', mst ce lv l = true -> eval_lvalue G e le m l loc ofs bf ->
    assign_loc G (typeof l) m loc ofs bf v m' -> Mem.unchanged_on (fun b z => ~ MO b z) m m'.
  Proof.
    intros ce Hce lv e le m HE l loc ofs bf v m' H Hl1 Ha. unfold mst in H.
    destruct l as [| | | | | | | | | | | l0 f ty | |]; try discriminate H. destruct l0 as [| | | | x t | | | | | | | | |]; try discriminate H. destruct t; try discriminate H.
    apply andb_prop in H as [H Hd]. apply andb_prop in H as [Hx Hlv]. apply Pos.eqb_eq in Hx. subst x. apply negb_true_iff in Hlv. cbn [typeof] in Ha.
    destruct (access_mode ty) as [ch | | |] eqn:Am; try discriminate Hd. destruct (fld_off ce _ f _) as [d |] eqn:Fo; [ | discriminate Hd ].
    apply andb_prop in Hd as [Hd D3]. apply andb_prop in Hd as [D1 D2]. apply Z.leb_le in D1, D2.
    assert (B : Genv.find_symbol G MISTP = Some loc /\ ofs = Ptrofs.repr d /\ bf = Full).
    { inv Hl1; (match goal with Hx : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hx end);
      (match goal with Hx : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hx end);
      try (match goal with Hx : e ! MISTP = Some _ |- _ => destruct (proj1 HE _ _ _ Hx) as (_ & _ & Q); congruence end);
      (match goal with Hx : deref_loc _ _ _ _ _ _ |- _ => inv Hx end); try (match goal with Hx : access_mode _ = _ |- _ => cbn in Hx; discriminate Hx end);
      (match goal with Hx : typeof _ = _ |- _ => cbn [typeof] in Hx; try discriminate Hx; injection Hx as <- <- end).
      match goal with Hc : _ ! _ = Some ?co, Hf : field_offset _ _ _ = Errors.OK _ |- _ => destruct (fld_off_sound _ _ Hce _ _ _ _ _ _ _ _ _ Fo (or_introl (conj eq_refl (conj Hc Hf)))) as (-> & ->) end.
      split; [ assumption | split; [ | reflexivity ] ]. rewrite Ptrofs.add_zero_l. reflexivity. }
    destruct B as (S & -> & ->). inv Ha; [ | congruence ].
    match goal with Hx : access_mode _ = By_value _ |- _ => rewrite Am in Hx; injection Hx as <- end.
    match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hs; rewrite Ptrofs.unsigned_repr in Hs by (pose proof (size_chunk_pos ch); change Ptrofs.max_unsigned with 4294967295; lia) end.
    eapply Mem.store_unchanged_on; [ eassumption | ]. intros i0 Hi N. apply N. split; [ exact S | ]. apply orb_true_iff in D3 as [D3 | D3]; apply Z.leb_le in D3; lia.
  Qed.
  Lemma d_ld : forall ch m m' g b z, Ple NB (Mem.nextblock m) -> DFR m m' -> Genv.find_symbol G g = Some b -> mem_i g al4 = false ->
    Pos.eqb g POOL = false -> Mem.load ch m' b z = Mem.load ch m b z.
  Proof.
    intros ch m m' g b z N U S E1 E2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (g_valid _ _ _ N S)).
    intros i _. left. exact (pb_glob g b S E1 E2).
  Qed.
  Lemma r_ld : forall ch m m' g b z, Ple NB (Mem.nextblock m) -> LRel m m' -> Genv.find_symbol G g = Some b -> mem_i g skipl = false ->
    Mem.load ch m' b z = Mem.load ch m b z.
  Proof.
    intros ch m m' g b z N U S E1. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (g_valid _ _ _ N S)).
    intros i _. left. exact (gk_glob g b i S E1).
  Qed.
  (* a cell of a block that is no global (the surface pools) *)
  Lemma r_ld_b : forall ch m m' b z, Ple NB (Mem.nextblock m) -> LRel m m' -> Ple (Genv.genv_next G) b -> Plt b nb0 ->
    Mem.load ch m' b z = Mem.load ch m b z.
  Proof.
    intros ch m m' b z N U Hlo Hhi. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Plt_Ple_trans _ _ _ Hhi N)).
    intros i _. left. split; [ exact Hhi | ]. intros g _ Sg. exfalso.
    exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sg) Hlo)).
  Qed.
  Lemma r_ld_s : forall ch m m' d, Ple NB (Mem.nextblock m) -> LRel m m' ->
    In (d, d + size_chunk ch) RSL ->
    Mem.load ch m' pool (k0 * OW.OSZ + d) = Mem.load ch m pool (k0 * OW.OSZ + d).
  Proof.
    intros ch m m' d N U Hd. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (g_valid _ _ _ N Hp)).
    intros i Hi. right. split; [ reflexivity | ]. exists (d, d + size_chunk ch). split; [ exact Hd | cbn [fst snd]; lia ].
  Qed.
  Lemma rel_refl : forall m, LRel m m. Proof. intros m. apply Mem.unchanged_on_refl. Qed.
  Lemma rel_trans : forall m1 m2 m3, LRel m1 m2 -> LRel m2 m3 -> LRel m1 m3.
  Proof. intros m1 m2 m3 A B. exact (Mem.unchanged_on_trans _ _ _ _ A B). Qed.

  (* the running slot's respawn cells *)
  Lemma resp_keep : forall m m', Ple NB (Mem.nextblock m) -> LRel m m' -> OW.resp_ok G pool m k0 -> OW.resp_ok G pool m' k0.
  Proof.
    intros m m' N R (t & L & T1 & T2).
    pose proof (r_ld_s Mint16signed m m' OW.O_RTYPE N R (or_intror (or_introl eq_refl))) as E1.
    pose proof (r_ld_s Mint32 m m' OW.O_RINFO N R (or_intror (or_intror (or_intror (or_introl eq_refl))))) as E2.
    exists t. split; [ rewrite E1; exact L | rewrite E2; split; [ | exact T2 ] ].
    intros E. destruct (T1 E) as (b & o & Li & D). exists b, o. split; [ exact Li | ].
    destruct D as [D | (no & (bn & Sn & Ln) & D)]; [ left; exact D | right ]. exists no. split; [ | exact D ].
    exists bn. split; [ exact Sn | ]. rewrite (r_ld _ m m' _ _ _ N R Sn eq_refl). exact Ln.
  Qed.
  Lemma nodup_mid : forall (l r : list Z) k j, NoDup (l ++ k :: r) -> In j l -> j <> k.
  Proof. intros l r k j H Hj ->. apply (NoDup_remove_2 _ _ _ H). apply in_or_app. left. exact Hj. Qed.
  Lemma in_cat : forall (rs : list (list Z)) i k, In k (nth i rs []) -> In k (concat rs).
  Proof.
    induction rs as [| l rs IH]; intros [| i] k H; cbn [nth concat] in *; try (destruct H; fail).
    - apply in_or_app. left. exact H.
    - apply in_or_app. right. exact (IH i k H).
  Qed.

  (* the invariant from its parts, the globals kept by LRel *)
  Lemma tabs_skip : forallb (fun t => negb (mem_i t skipl)) tab_l = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma bset_skip : forallb (fun t => negb (mem_i t skipl)) bset = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma aud_al4 : forallb (fun t => negb (mem_i t al4) && negb (Pos.eqb t POOL)) FfWorld.aud_ls_ids = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma fb_in : forall (h : ident -> bool) l x, forallb h l = true -> In x l -> h x = true.
  Proof. intros h l x H I. exact (proj1 (forallb_forall h l) H x I). Qed.

  (* LInv reads neither vmg's globals, nor a block that is no global (the
     surface pools), nor the running slot's cursor, stack
     and type: the script loop's own stores and a surface load keep it *)
  Definition VMC (b : block) (z : Z) : Prop :=
    (exists g, mem_i g vmw = true /\ Genv.find_symbol G g = Some b) \/ (forall g, Genv.find_symbol G g <> Some b) \/ (b = pool /\ (k0 * OW.OSZ + 460 <= z < k0 * OW.OSZ + 500 \/ k0 * OW.OSZ <= z < k0 * OW.OSZ + 2 \/ k0 * OW.OSZ + 524 <= z < k0 * OW.OSZ + 528 \/ k0 * OW.OSZ + 104 <= z < k0 * OW.OSZ + 108)).
  Lemma vm_np : ~ exists g, mem_i g vmw = true /\ Genv.find_symbol G g = Some pool.
  Proof. intros (g & Ig & Q). assert (g = POOL) by (eapply Genv.genv_vars_inj; eassumption). subst g. discriminate Ig. Qed.
  Definition GK2 (b : block) (z : Z) : Prop := (GK b z \/ RSC b z) /\ ~ VMC b z.
  Lemma vm_ld : forall ch m m' g b z, Ple NB (Mem.nextblock m) -> Mem.unchanged_on GK2 m m' -> Genv.find_symbol G g = Some b -> mem_i g skipl = false ->
    mem_i g vmw = false -> Mem.load ch m' b z = Mem.load ch m b z.
  Proof.
    intros ch m m' g b z N U S E1 E2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (g_valid _ _ _ N S)).
    intros i _. split; [ left; exact (gk_glob g b i S E1) | ]. intros [(x & Ix & Q) | [Q | (Q & _)]].
    - assert (x = g) by (eapply Genv.genv_vars_inj; eassumption). subst x. congruence.
    - exact (Q g S).
    - subst b. assert (x : g = POOL) by (eapply Genv.genv_vars_inj; eassumption). subst g. discriminate E1.
  Qed.
  Lemma vm_ld_s : forall ch m m' d, Ple NB (Mem.nextblock m) -> Mem.unchanged_on GK2 m m' ->
    In (d, d + size_chunk ch) [(502, 504); (536, 540); (604, 608)] ->
    Mem.load ch m' pool (k0 * OW.OSZ + d) = Mem.load ch m pool (k0 * OW.OSZ + d).
  Proof.
    intros ch m m' d N U Hd. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (g_valid _ _ _ N Hp)).
    intros i Hi. split.
    - right. split; [ reflexivity | ]. exists (d, d + size_chunk ch). split; [ cbn [RSL In]; cbn [In] in Hd; tauto | cbn [fst snd]; lia ].
    - intros [Q | [Q | (_ & Q)]]; [ exact (vm_np Q) | exact (Q _ Hp) | ].
      cbn [In] in Hd. repeat (destruct Hd as [Hd | Hd]; [ injection Hd as ? ?; lia | ]). destruct Hd.
  Qed.
  Lemma vm_resp : forall m m', Ple NB (Mem.nextblock m) -> Mem.unchanged_on GK2 m m' -> OW.resp_ok G pool m k0 -> OW.resp_ok G pool m' k0.
  Proof.
    intros m m' N R (t & L & T1 & T2).
    pose proof (vm_ld_s Mint16signed m m' OW.O_RTYPE N R (or_introl eq_refl)) as E1.
    pose proof (vm_ld_s Mint32 m m' OW.O_RINFO N R (or_intror (or_intror (or_introl eq_refl)))) as E2.
    exists t. split; [ rewrite E1; exact L | rewrite E2; split; [ | exact T2 ] ].
    intros E. destruct (T1 E) as (b & o & Li & D). exists b, o. split; [ exact Li | ].
    destruct D as [D | (no & (bn & Sn & Ln) & D)]; [ left; exact D | right ]. exists no. split; [ | exact D ].
    exists bn. split; [ exact Sn | ]. rewrite (vm_ld _ m m' _ _ _ N R Sn eq_refl eq_refl). exact Ln.
  Qed.
  Lemma bc_skip : forallb (fun t => negb (mem_i t vmw)) (tab_l ++ bset ++ FfWorld.aud_ls_ids) = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma bc_ne : forall t, In t tab_l \/ In t bset \/ In t FfWorld.aud_ls_ids -> mem_i t vmw = false.
  Proof. intros t H. apply negb_true_iff. apply (fb_in _ _ t bc_skip). rewrite !in_app_iff. exact H. Qed.

  Lemma inv_mk2 : forall m m', LInv m -> Mem.unchanged_on GK2 m m' ->
    (exists rs fs, OW.rings m' pool la = Some rs /\ OW.free_list m' pool fl = Some fs /\ NoDup (concat rs ++ fs)
       /\ exists i, (i < LM)%nat /\ In k0 (nth i rs [])) -> OW.gfx_ok G pool m' -> FfWorld.aud_w G m' -> LInv m'.
  Proof.
    intros m m' [N C O _ RS _ _ S T] R L' GF A. constructor; [ | | | exact L' | exact (vm_resp m m' N R RS) | exact GF | exact A | | ].
    - exact (Ple_trans _ _ _ N (Mem.unchanged_on_nextblock _ _ _ R)).
    - rewrite (vm_ld _ m m' _ _ _ N R HgB eq_refl eq_refl). exact C.
    - rewrite (vm_ld _ m m' _ _ _ N R Hgl eq_refl eq_refl). exact O.
    - intros s b Hs Sb. destruct (S s b Hs Sb) as (w & L & W). exists w. split; [ | exact W ].
      rewrite (vm_ld _ m m' s b _ N R Sb); [ exact L | | exact (bc_ne s (or_intror (or_introl Hs))) ].
      apply negb_true_iff. exact (fb_in _ _ s bset_skip Hs).
    - refine (tabs_keep G m m' _ T). intros b ch z (x & Hx & Sx). apply tab_l_eq in Hx.
      apply (vm_ld _ m m' x b _ N R Sx); [ | exact (bc_ne x (or_introl Hx)) ].
      apply negb_true_iff. exact (fb_in _ _ x tabs_skip Hx).
  Qed.
  Lemma inv_mk : forall m m', LInv m -> LRel m m' ->
    (exists rs fs, OW.rings m' pool la = Some rs /\ OW.free_list m' pool fl = Some fs /\ NoDup (concat rs ++ fs)
       /\ exists i, (i < LM)%nat /\ In k0 (nth i rs [])) -> OW.gfx_ok G pool m' -> FfWorld.aud_w G m' -> LInv m'.
  Proof. intros m m' H R. exact (inv_mk2 m m' H (Mem.unchanged_on_implies _ _ _ _ R (fun b z Hz _ => proj1 Hz))). Qed.

  Definition DFP2 (b : block) (z : Z) : Prop := DFP b z /\ ~ VMC b z.
  Lemma dvm_inv : forall m m', LInv m -> Mem.unchanged_on DFP2 m m' -> LInv m'.
  Proof.
    intros m m' H U. assert (R : Mem.unchanged_on GK2 m m') by exact (Mem.unchanged_on_implies _ _ _ _ U (fun b z Hz _ => conj (gk_dfp b z (proj1 Hz)) (proj2 Hz))).
    destruct (i_ls m H) as (rs & fs & L1 & L2 & L3).
    pose proof (i_nb m H) as N.
    assert (Nl : pool <> la) by exact (ne_g _ _ _ _ Hp Hl eq_refl).
    assert (Nb : pool <> bpg) by exact (ne_g _ _ _ _ Hp Hb eq_refl).
    assert (NV : forall g b z, Genv.find_symbol G g = Some b -> Pos.eqb g POOL = false -> mem_i g vmw = false -> ~ VMC b z).
    { intros g b z S E1 E2 [(x & Ix & Q) | [Q | (Q & _)]]; [ | exact (Q g S) | exact (ne_g _ _ _ _ S Hp E1 Q) ].
      assert (x = g) by (eapply Genv.genv_vars_inj; eassumption). subst x. congruence. }
    assert (NP : forall j d, 0 <= j < OW.NSLOT -> 2 <= d < 104 -> ~ VMC pool (j * OW.OSZ + d)).
    { intros j d Hj Hd [Q | [Q | (_ & Q)]]; [ exact (vm_np Q) | exact (Q _ Hp) | ]. change OW.OSZ with 608 in Q. destruct (Z_lt_le_dec j k0); lia. }
    assert (Pl : forall i, DFP2 la i) by (intros i; split; [ left; exact (pb_glob _ _ Hl eq_refl eq_refl) | exact (NV _ _ i Hl eq_refl eq_refl) ]).
    assert (Pf : forall i, DFP2 fl i) by (intros i; split; [ left; exact (pb_glob _ _ Hf eq_refl eq_refl) | exact (NV _ _ i Hf eq_refl eq_refl) ]).
    assert (QR : forall j i, 0 <= j < OW.NSLOT -> j * OW.OSZ + OW.O_NEXT <= i < j * OW.OSZ + OW.O_PREV + 4 -> DFP2 pool i).
    { intros j i Hj Hi. unfold OW.O_NEXT, OW.O_PREV in Hi.
      split; [ | replace i with (j * OW.OSZ + (i - j * OW.OSZ)) by lia; apply (NP j _ Hj); lia ]. right. split; [ reflexivity | ]. exists j, (96, 104). split; [ exact Hj | split; [ cbn; tauto | ] ].
      cbn [fst snd]. lia. }
    assert (QC : forall b z, ObjAlloc.GCELL pool bpg b z -> DFP2 b z).
    { intros b z [(-> & j & Hj & Hz) | (-> & Hz)]; [ | split; [ left; exact (pb_glob _ _ Hb eq_refl eq_refl) | exact (NV _ _ z Hb eq_refl eq_refl) ] ].
      unfold OW.G_PREV, OW.G_CHILD in Hz.
      split; [ | replace z with (j * OW.OSZ + (z - j * OW.OSZ)) by lia; apply (NP j _ Hj); lia ]. right. split; [ reflexivity | ]. exists j, (4, 20). split; [ exact Hj | split; [ cbn; tauto | ] ].
      cbn [fst snd]. lia. }
    apply (inv_mk2 m m' H R).
    - exists rs, fs. split; [ exact (ObjAlloc.rings_keep pool la DFP2 QR Pl _ m' _ Nl U L1) | split; [ | exact L3 ] ].
      exact (ObjAlloc.free_keep pool fl DFP2 QR Pf _ m' _ U L2).
    - apply (proj2 (ObjAlloc.gfx_at_iff pool bpg Nb G m' Hb)).
      exact (ObjAlloc.gfx_keep pool bpg DFP2 _ m' U QC (proj1 (ObjAlloc.gfx_at_iff pool bpg Nb G m Hb) (i_gf m H))).
    - refine (FfWorld.aud_w_unch G m m' _ (i_au m H)). intros b ch z (g & Hg & Sg).
      pose proof (fb_in _ _ g aud_al4 Hg) as E. cbv beta in E. apply andb_prop in E as [E1 E2]. apply negb_true_iff in E1, E2.
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (g_valid _ _ _ N Sg)). intros i _.
      split; [ left; exact (pb_glob g b Sg E1 E2) | exact (NV g b i Sg E2 (bc_ne g (or_intror (or_intror Hg)))) ].
  Qed.

  (* ---- spawn_object_at_origin ---- *)
  Lemma d_inv : forall m m', LInv m -> DFR m m' -> LInv m' /\ LRel m m'.
  Proof.
    intros m m' H U. split; [ exact (dvm_inv m m' H (Mem.unchanged_on_implies _ _ _ _ U (fun b z Hz _ => proj1 Hz))) | ].
    exact (Mem.unchanged_on_implies _ _ _ _ U (fun b z Hz _ => gk_dfp b z Hz)).
  Qed.

  Definition akv (k : ak) (v : val) : Prop :=
    match k with
    | AK KSelf => SVv pool oc v | AK KNp => NPv XA4 G NB pool gB v | AK KAny => True | AK KFresh => slotv v
    | AK KCel => CVv' v | AK KMat => False
    | AB => BV v
    | AG g => exists b, Genv.find_symbol G g = Some b /\ v = Vptr b Ptrofs.zero
    | AI n => v = Vint n
    | AM => forall b o, v = Vptr b o -> b = pool /\ exists j d, 0 <= j < OW.NSLOT /\ 0 <= d /\ d + 64 <= OW.OSZ /\ hits XL d 64 = false
              /\ Ptrofs.unsigned o = j * OW.OSZ + d
    end.
  Definition l_sem (fd : Clight.fundef) (ks : list ak) (rf : bool) : Prop :=
    forall m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres -> Forall2 akv ks vargs -> LInv m ->
      LInv m' /\ LRel m m' /\ (rf = true -> slotv vres).

  Lemma is_fn : forall i g f b fd, option_map snd (s_body g i) = Some f -> Genv.find_symbol G g = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
  Proof.
    intros i g f b fd H Hs Hff. unfold s_body in H.
    destruct (nth_error lprogs i) as [q|] eqn:Hn; [ | discriminate H ].
    destruct ((prog_defmap q) ! g) as [[[fn|ef]|v]|] eqn:Edm; try discriminate H. injection H as <-.
    exact (SpawnNv.pin lp _ _ _ _ _ (oLO lp H12 i q Hn) Edm Hs Hff).
  Qed.

  (* an eviction takes list 12's head: the running slot is on another list, or there is a free slot *)
  Definition ROOM (m : mem) : Prop := LM = 12%nat \/ forall fs, OW.free_list m pool fl = Some fs -> fs <> [].
  Lemma spawn_room : forall b fd, Genv.find_symbol G SPAWN = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    forall m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres -> Forall2 akv [any; any; any; AB] vargs -> LInv m -> ROOM m ->
      LInv m' /\ LRel m m' /\ (true = true -> slotv vres).
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev Hva H HR.
    assert (Efd : fd = Internal object_helpers.f_spawn_object_at_origin)
      by (refine (is_fn 21 _ _ _ _ _ Hs Hff); vm_compute; reflexivity).
    rewrite Efd in Hev. repeat match goal with Hx : Forall2 akv _ _ |- _ => inversion Hx; subst; clear Hx end.
    match goal with Hx : akv AB _ |- _ => destruct Hx as (s & bs & Hin & Sbs & ->) end.
    destruct (i_ls m H) as (rs & fs & L1 & L2 & L3 & i0 & Hi0 & K0). pose proof (i_nb m H) as N.
    destruct (i_sc m H s bs Hin Sbs) as (w & Lw & W13 & W4 & W5 & W10).
    destruct (ObjOrigin.origin_real lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ _ bs Ptrofs.zero w _ _ _
                L1 L2 L3 (i_gf m H) (i_go m H) Lw W13 W4 W5 W10
                (fun _ => conj (proj1 (AudioInv.aud_w_eq G m) (i_au m H)) (Ple_trans _ _ _ Hnb0 N)) Hev)
      as (m1 & rs1 & k & fs' & Tk & Hk & Ev & R' & F' & Gx & U & _).
    pose proof (FullPool.took_unch lp pool la fl bpg _ _ _ _ _ _ _ Tk) as U1.
    assert (GKA : forall x z, GK x z -> ObjAlloc.AKEEP pool la fl bpg x z /\ ObjCreate.KP pool (k * OW.OSZ) x z /\ ~ LsContract.gblk G UnloadObj.ws_u x).
    { intros x z Kx. pose proof (gk_ne _ _ Kx) as Nx.
      assert (N2 : x <> pool) by (intros ->; exact (Nx POOL eq_refl eq_refl Hp)). assert (N3 : x <> la) by (intros ->; exact (Nx OLP._gObjectListArray eq_refl eq_refl Hl)).
      assert (N4 : x <> fl) by (intros ->; exact (Nx OLP._gFreeObjectList eq_refl eq_refl Hf)). assert (N5 : x <> bpg) by (intros ->; exact (Nx area._gObjParentGraphNode eq_refl eq_refl Hb)).
      split; [ | split; [ left; exact N2 | ] ].
      - split; [ intros [(E' & _) | (E' & _)]; [ exact (N2 E') | exact (N5 E') ] | intros [(E' & _) | [E' | E']]; [ exact (N2 E') | exact (N3 E') | exact (N4 E') ] ].
      - intros (x0 & Hx0 & Sx0). refine (Nx x0 _ _ Sx0); [ unfold skipl; rewrite !mem_i_app, (mem_i_in _ _ Hx0), !orb_true_r; reflexivity | ].
        apply Pos.eqb_neq. intros ->. apply mem_i_in in Hx0. discriminate Hx0. }
    assert (N1 : Ple NB (Mem.nextblock m1)) by exact (Ple_trans _ _ _ N (Mem.unchanged_on_nextblock _ _ _ U1)).
    assert (Len : List.length rs = OW.NLIST) by exact (proj1 (proj1 (ObjRing.rings_iff pool m la rs (ne_g _ _ _ _ Hp Hl eq_refl)) L1)).
    assert (Hi : (Z.to_nat (ObjMake.bhv_list w) < OW.NLIST)%nat).
    { change OW.NLIST with 13%nat. pose proof (Int.unsigned_range (ObjMake.idx_v w)). unfold ObjMake.bhv_list in *. lia. }
    (* the slot handed out is new: the running slot keeps its place *)
    assert (NK : NoDup (concat rs1 ++ k :: fs') /\ In k0 (nth i0 rs1 [])).
    { destruct Tk as [(E & _ & ->) | (E & E' & (l & t1 & r & E12 & -> & _))].
      - subst fs. split; assumption.
      - subst fs fs'. assert (L12 : (12 < List.length rs)%nat) by (rewrite Len; change OW.NLIST with 13%nat; lia).
        assert (I12 : (i0 < 12)%nat) by (destruct HR as [HR | HR]; [ rewrite HR in Hi0; exact Hi0 | exfalso; exact (HR [] L2 eq_refl) ]). split.
        + exact (Permutation_NoDup (Permutation_sym (UnloadOw.perm_rs rs [] [] l 12 k L12 E12)) L3).
        + rewrite ObjRing.upd_nth_ne by lia. exact K0. }
    destruct NK as (ND1 & K1). pose proof (nodup_mid _ _ _ _ ND1 (in_cat _ _ _ K1)) as Nk.
    assert (R : LRel m m').
    { assert (Q : forall b0 z, RSC b0 z -> ObjAlloc.AKEEP pool la fl bpg b0 z /\ ObjCreate.KP pool (k * OW.OSZ) b0 z /\ ~ LsContract.gblk G UnloadObj.ws_u b0).
      { intros b0 z (-> & r & Hr & Hz). change OW.OSZ with 608 in *.
        assert (Hz' : exists d, z = k0 * 608 + d /\ (0 <= d < 2 \/ 502 <= d < 504 \/ 536 <= d < 540 \/ 604 <= d < 608 \/ 460 <= d < 500 \/ 524 <= d < 528 \/ 104 <= d < 108)).
        { exists (z - k0 * 608). split; [ lia | ]. cbn [RSL In] in Hr. repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd] in Hz; lia | ]). destruct Hr. }
        clear r Hr Hz. destruct Hz' as (d & -> & Hd). split; [ | split ].
        - split; [ intros [(_ & j & Hj & Q) | (Q & _)]; [ | exact (ne_g _ _ _ _ Hp Hb eq_refl Q) ]
                 | intros [(_ & j & Hj & Q) | [Q | Q]]; [ | exact (ne_g _ _ _ _ Hp Hl eq_refl Q) | exact (ne_g _ _ _ _ Hp Hf eq_refl Q) ] ];
            change OW.OSZ with 608 in Q; unfold OW.G_PREV, OW.G_CHILD, OW.O_NEXT, OW.O_PREV in Q; lia.
        - unfold ObjCreate.KP. change OW.OSZ with 608. right. destruct (Z_lt_le_dec k0 k); lia.
        - intros (x0 & Hx0 & Sx0). assert (E0 : x0 = POOL) by (eapply Genv.genv_vars_inj; eassumption). subst x0.
          revert Hx0. apply mem_i_false. vm_compute. reflexivity. }
      assert (Q' : forall b0 z, GK b0 z \/ RSC b0 z -> ObjAlloc.AKEEP pool la fl bpg b0 z /\ ObjCreate.KP pool (k * OW.OSZ) b0 z /\ ~ LsContract.gblk G UnloadObj.ws_u b0)
        by (intros b0 z [Hz | Hz]; [ exact (GKA b0 z Hz) | exact (Q b0 z Hz) ]).
      apply (rel_trans _ m1).
      - exact (Mem.unchanged_on_implies _ _ _ _ U1 (fun x z Hz _ => Q' x z Hz)).
      - refine (Mem.unchanged_on_implies _ _ _ _ U (fun x z Hz _ => _)). destruct (Q' x z Hz) as (A1 & A2 & _). split; assumption. }
    split; [ | split; [ exact R | ] ].
    2:{ intros _ b0 o0 E. rewrite Ev in E. injection E as <- <-. split; [ reflexivity | exists k; split; [ exact Hk | reflexivity ] ]. }
    apply (inv_mk m m' H R); [ | exact Gx | ].
    - eexists. eexists. split; [ exact R' | split; [ exact F' | split; [ |
        exists i0; split; [ exact Hi0 | destruct (Nat.eq_dec i0 (Z.to_nat (ObjMake.bhv_list w))) as [E | Ne];
          [ subst i0; rewrite ObjRing.upd_nth_eq; [ apply in_or_app; left; exact K1 |
              destruct Tk as [(_ & _ & ->) | (_ & _ & (l & t1 & r & _ & -> & _))]; [ | rewrite ObjRing.upd_length ]; rewrite Len; exact Hi ]
          | rewrite ObjRing.upd_nth_ne by exact Ne; exact K1 ] ] ] ] ].
      destruct Tk as [(-> & _ & ->) | (-> & -> & (l & t1 & r & E12 & -> & _))].
      + refine (Permutation_NoDup (Permutation_sym (SpawnOw.perm_rs rs fs' _ k _)) L3). rewrite Len. exact Hi.
      + assert (L12 : (12 < List.length rs)%nat) by (rewrite Len; change OW.NLIST with 13%nat; lia).
        refine (Permutation_NoDup (Permutation_sym (SpawnOw.perm_rs (ObjRing.upd rs 12 l) [] _ k _)) _).
        * rewrite ObjRing.upd_length, Len. exact Hi.
        * exact (Permutation_NoDup (Permutation_sym (UnloadOw.perm_rs rs [] [] l 12 k L12 E12)) L3).
    - assert (A1 : FfWorld.aud_w G m1).
      { destruct Tk as [(_ & -> & _) | (_ & _ & (l & t1 & r & _ & _ & _ & _ & _ & _ & A & _))]; [ exact (i_au m H) | exact (proj2 (AudioInv.aud_w_eq G m1) A) ]. }
      refine (FfWorld.aud_w_unch G m1 m' _ A1). intros b0 ch z (g & Hg & Sg).
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (g_valid _ _ _ N1 Sg)). intros i _.
      assert (E : (negb (Pos.eqb g POOL) && negb (Pos.eqb g OLP._gObjectListArray) && negb (Pos.eqb g OLP._gFreeObjectList) && negb (Pos.eqb g area._gObjParentGraphNode)) = true)
        by exact (fb_in (fun g => negb (Pos.eqb g POOL) && negb (Pos.eqb g OLP._gObjectListArray) && negb (Pos.eqb g OLP._gFreeObjectList) && negb (Pos.eqb g area._gObjParentGraphNode)) FfWorld.aud_ls_ids g ltac:(vm_compute; reflexivity) Hg).
      apply andb_prop in E as [E E5]. apply andb_prop in E as [E E4]. apply andb_prop in E as [E2 E3]. apply negb_true_iff in E2, E3, E4, E5.
      pose proof (ne_g _ _ _ _ Sg Hp E2) as N2. pose proof (ne_g _ _ _ _ Sg Hl E3) as N3.
      pose proof (ne_g _ _ _ _ Sg Hf E4) as N4. pose proof (ne_g _ _ _ _ Sg Hb E5) as N5.
      split; [ | left; exact N2 ].
      split; [ intros [(E' & _) | (E' & _)]; [ exact (N2 E') | exact (N5 E') ] | intros [(E' & _) | [E' | E']]; [ exact (N2 E') | exact (N3 E') | exact (N4 E') ] ].
  Qed.
  Lemma spawn_leaf : LM = 12%nat -> forall b fd, Genv.find_symbol G SPAWN = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    l_sem fd [any; any; any; AB] true.
  Proof. intros E b fd Hs Hff m vargs t m' vres Hev Hva H. exact (spawn_room b fd Hs Hff m vargs t m' vres Hev Hva H (or_introl E)). Qed.
  Lemma sqrtf_leaf : forall b fd, Genv.find_symbol G math_util._sqrtf = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    l_sem fd [any] false.
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev _ H. rewrite (MtxfBody.sqrtf_memid lp H12 Hsq b fd m vargs t m' vres Hs Hff Hev).
    split; [ exact H | split; [ apply rel_refl | discriminate ] ].
  Qed.

  (* ---- expressions with the number parameters filled in ---- *)
  Definition KCT (kc : list (ident * int)) (le : temp_env) : Prop := forall t v n, le ! t = Some v -> kc_find t kc = Some n -> v = Vint n.
  Lemma sub_ty : forall kc a, typeof (sub kc a) = typeof a.
  Proof.
    intros kc a. destruct a; try reflexivity; cbn [sub].
    - destruct (kc_find i kc); reflexivity.
    - destruct b; try reflexivity. destruct (sub kc a1); try reflexivity. destruct t0 as [|[] [] | | | | | | |]; try reflexivity.
      destruct (sub kc a2); try reflexivity. destruct t0 as [|[] [] | | | | | | |]; try reflexivity.
      destruct t as [|[] [] | | | | | | |]; reflexivity.
  Qed.
  Lemma sub_ok : forall kc e le m, KCT kc le ->
    (forall a v, eval_expr G e le m a v -> eval_expr G e le m (sub kc a) v)
    /\ (forall a b o bf, eval_lvalue G e le m a b o bf -> eval_lvalue G e le m (sub kc a) b o bf).
  Proof.
    intros kc e le m HK. apply eval_expr_lvalue_ind; intros; cbn [sub]; try (econstructor; eassumption).
    - destruct (kc_find id kc) as [n|] eqn:E; [ rewrite (HK _ _ _ H E); constructor | constructor; exact H ].
    - econstructor; [ eassumption | rewrite sub_ty; assumption ].
    - assert (D : eval_expr G e le m (Ebinop op (sub kc a1) (sub kc a2) ty) v).
      { econstructor; [ eassumption | eassumption | rewrite !sub_ty; assumption ]. }
      destruct op; try exact D. destruct (sub kc a1) eqn:E1; try exact D. destruct t as [|[] [] | | | | | | |]; try exact D.
      destruct (sub kc a2) eqn:E2; try exact D. destruct t as [|[] [] | | | | | | |]; try exact D.
      destruct ty as [|[] [] | | | | | | |]; try exact D.
      inv D; [ | match goal with Hx : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hx end ].
      repeat match goal with Hx : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        inv Hx; [ | match goal with Hy : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hy end ] end.
      match goal with Hx : sem_binary_operation _ _ (Vint _) _ (Vint _) _ _ = Some ?w |- _ => cbn in Hx; injection Hx as <- end. constructor.
    - econstructor; [ eassumption | rewrite sub_ty; assumption ].
    - destruct a; try (match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => solve [ inv Hx ] end); cbn [sub] in *;
        (eapply eval_Elvalue; [ eassumption | ]);
        match goal with Hd : deref_loc ?t1 _ _ _ _ _ |- deref_loc ?t2 _ _ _ _ _ => exact Hd end.
    - eapply eval_Efield_struct; [ eassumption | rewrite sub_ty; eassumption | eassumption | eassumption ].
    - eapply eval_Efield_union; [ eassumption | rewrite sub_ty; eassumption | eassumption | eassumption ].
  Qed.

  (* ---- the temporaries ---- *)
  Record Tm (ss sn : list ident) (sf : list ident * list ident) (sb : list ident) (kc : list (ident * int)) (le : temp_env) : Prop := {
    t_ti : TI' ss sn le;
    t_fr : forall t v, le ! t = Some v -> mem_i t (fst sf) = true -> slotv v;
    t_ce : forall t v, le ! t = Some v -> mem_i t (snd sf) = true -> CVv' v;
    t_b : forall t v, le ! t = Some v -> mem_i t sb = true -> BV v;
    t_k : KCT kc le }.
  Lemma sv_slot : forall v, SVv pool oc v -> slotv v.
  Proof. intros v H b o E. destruct (H b o E) as (-> & ->). split; [ reflexivity | exists k0; split; [ exact Hk0 | reflexivity ] ]. Qed.

  Section EX.
    Variable ce : composite_env.
    Hypothesis Hce : cext G ce.
    Variables (ss sn : list ident) (sf : list ident * list ident) (sb : list ident) (kc : list (ident * int)) (lv : list ident).
    Variables (e : env) (le : temp_env) (m : mem).
    Hypothesis T : Tm ss sn sf sb kc le.
    Hypothesis HE : EI' lv e.
    Let HT := t_ti _ _ _ _ _ _ T.

    Lemma slot_ex : forall a v, eval_expr G e le m a v -> selfv (fst sf) a || selfv ss a = true -> slotv v.
    Proof.
      intros a v Hev Hs. apply orb_true_iff in Hs as [Hs | Hs].
      - exact (selfv_gen G (fun b o => b = pool /\ SLO o) e le m (fst sf) (fun t v0 Hg Hm => t_fr _ _ _ _ _ _ T t v0 Hg Hm) a v Hev Hs).
      - exact (sv_slot v (selfv_sound XA4 G NB pool gB oc ss sn e le m HT a v Hev Hs)).
    Qed.
    Lemma pad_ex : forall ts, (forall t v, le ! t = Some v -> mem_i t ts = true -> slotv v) ->
      (forall a v, eval_expr G e le m a v -> forall d, pad ce ts a = Some d -> forall b o, v = Vptr b o ->
         b = pool /\ exists o0, SLO o0 /\ o = Ptrofs.add o0 (Ptrofs.repr d))
      /\ (forall a b o bf, eval_lvalue G e le m a b o bf -> forall d, lad ce ts a = Some d ->
         b = pool /\ (exists o0, SLO o0 /\ o = Ptrofs.add o0 (Ptrofs.repr d)) /\ bf = Full).
    Proof.
      intros ts Ht. exact (pad_gen XA4 G NB pool gB oc Hp HgB ce Hce ss sn e le m HT lv HE ts SLO Ht).
    Qed.
    Lemma ss_slot : forall t v, le ! t = Some v -> mem_i t ss = true -> slotv v.
    Proof. intros t v Hg Hm. exact (sv_slot v (proj1 (HT t v Hg) Hm)). Qed.

    Lemma d_slot : forall ts l loc ofs bf v m', (forall t v, le ! t = Some v -> mem_i t ts = true -> slotv v) ->
      self_store ce ts OSZ l && own_ok XL ce ts l = true -> eval_lvalue G e le m l loc ofs bf ->
      assign_loc G (typeof l) m loc ofs bf v m' -> DFR m m'.
    Proof.
      intros ts l loc ofs bf v m' Ht H Hl1 Ha. apply andb_prop in H as [H1 H2]. unfold self_store in H1. unfold own_ok in H2.
      destruct (access_mode (typeof l)) eqn:Ea; try discriminate H1. destruct (lad ce ts l) as [d|] eqn:Ed; [ | discriminate H1 ].
      apply negb_true_iff in H2. apply andb_prop in H1 as [H0 Hsz]. apply Z.leb_le in H0, Hsz.
      destruct (proj2 (pad_ex ts Ht) _ _ _ _ Hl1 d Ed) as (-> & (o0 & Ho0 & ->) & ->). pose proof (size_chunk_pos m0) as Hpos.
      change OSZ with OW.OSZ in Hsz.
      destruct (slo_off o0 d Ho0 ltac:(lia)) as (j & Hj & Eo).
      inv Ha; [ | congruence ].
      match goal with Hx : access_mode _ = By_value _ |- _ => rewrite Ea in Hx; injection Hx as <- end.
      match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hs; rewrite Eo in Hs end.
      eapply Mem.store_unchanged_on; [ eassumption | ]. intros i Hi [(E & _) | (_ & Hbd)]; [ exact (pool_PB E) | ].
      exact (lk_off j d (size_chunk m0) i Hj H0 Hsz H2 Hi Hbd).
    Qed.

    Lemma d_store : forall l r loc ofs bf v m', st_store XA4 XL ce lv ss sn sf OSZ l r = true -> eval_lvalue G e le m l loc ofs bf ->
      assign_loc G (typeof l) m loc ofs bf v m' -> DFR m m'.
    Proof.
      intros l r loc ofs bf v m' H Hl1 Ha. unfold st_store in H. apply andb_prop in H as [_ H].
      apply orb_true_iff in H as [H | Hcel]; [ apply orb_true_iff in H as [H | Hfr]; [ apply orb_true_iff in H as [Hnp | Hself] | ] | ].
      - destruct (proj1 (proj2 (s_eval XA4 G NB pool gB oc Hp HgB ce Hce ss sn e le m HT lv HE) _ _ _ _ Hl1) Hnp) as (Hq1 & Hq2).
        apply (assign_loc_unch _ _ _ _ _ _ _ _ _ Ha). intros i [(E & _) | (E & _)]; [ exact (Hq2 E) | exact (Hq1 E) ].
      - exact (d_slot ss l loc ofs bf v m' ss_slot Hself Hl1 Ha).
      - exact (d_slot (fst sf) l loc ofs bf v m' (t_fr _ _ _ _ _ _ T) Hfr Hl1 Ha).
      - unfold cel_store in Hcel. destruct l as [| | | | | | lp0 ty0 | | | | | | |]; try discriminate Hcel.
        destruct lp0; try discriminate Hcel. apply andb_prop in Hcel as [Hm Hsz]. inv Hl1. cbn [typeof] in Ha.
        match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He end;
          [ | match goal with Hl' : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl' end ].
        match goal with Hg : le ! _ = Some _ |- _ => pose proof (t_ce _ _ _ _ _ _ T _ _ Hg Hm _ _ eq_refl) as Hcv end.
        destruct Hcv as [(Hq1 & Hq2) | (-> & d & -> & D0 & D4 & Dh)].
        + apply (assign_loc_unch _ _ _ _ _ _ _ _ _ Ha). intros i0 [(E & _) | (E & _)]; [ exact (Hq2 E) | exact (Hq1 E) ].
        + destruct (access_mode ty0) eqn:Ea; try discriminate Hsz. apply Z.leb_le in Hsz.
          change OSZ with OW.OSZ in D4.
          destruct (slo_off oc d (ex_intro _ k0 (conj Hk0 eq_refl)) ltac:(lia)) as (j & Hj & Eo).
          inv Ha; [ | congruence ].
          match goal with Hx : access_mode _ = By_value _ |- _ => rewrite Ea in Hx; injection Hx as <- end.
          match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hs; rewrite Eo in Hs end.
          eapply Mem.store_unchanged_on; [ eassumption | ]. intros z0 Hz0 [(E & _) | (_ & Hbd)]; [ exact (pool_PB E) | ].
          refine (lk_off j d 4 z0 Hj D0 D4 Dh _ Hbd). lia.
    Qed.

    Lemma arr_glob : forall s t n a v, mem_i s lv = false -> eval_expr G e le m (Evar s (Tarray t n a)) v ->
      exists b, Genv.find_symbol G s = Some b /\ v = Vptr b Ptrofs.zero.
    Proof.
      intros s t n a v Hlv Hev. inv Hev. match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end.
      { match goal with Hx : e ! s = Some _ |- _ => destruct (proj1 HE _ _ _ Hx) as (_ & _ & E); congruence end. }
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
        try (match goal with Hz : access_mode _ = _ |- _ => cbn in Hz; discriminate Hz end).
      eexists. split; [ eassumption | reflexivity ].
    Qed.
    Lemma adr_glob : forall s t ty v, mem_i s lv = false -> eval_expr G e le m (Eaddrof (Evar s t) ty) v ->
      exists b, Genv.find_symbol G s = Some b /\ v = Vptr b Ptrofs.zero.
    Proof.
      intros s t ty v Hlv Hev. inv Hev; [ | match goal with Hx : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hx end ].
      match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end.
      { match goal with Hx : e ! s = Some _ |- _ => destruct (proj1 HE _ _ _ Hx) as (_ & _ & E); congruence end. }
      eexists. split; [ eassumption | reflexivity ].
    Qed.
    Lemma cast_pp : forall b o ty1 ty2 v, sem_cast (Vptr b o) ty1 ty2 m = Some v -> ptr_ty ty2 = true -> v = Vptr b o.
    Proof. intros b o ty1 ty2 v H H2. destruct ty2; try discriminate H2. exact (CensusV2.sem_cast_vptr_ptr _ _ _ _ _ _ _ H).
  Qed.

    Lemma ak_sound : forall k ty a v1 v2, ak_ok bset ce ss sn sf sb lv k ty (sub kc a) = true ->
      eval_expr G e le m a v1 -> sem_cast v1 (typeof a) ty m = Some v2 -> akv k v2.
    Proof.
      intros k ty a v1 v2 H Hev0 Hc. pose proof (proj1 (sub_ok kc e le m (t_k _ _ _ _ _ _ T)) _ _ Hev0) as Hev.
      rewrite <- (sub_ty kc a) in Hc. set (a' := sub kc a) in *. clearbody a'. clear Hev0 a.
      pose proof (proj1 (s_eval XA4 G NB pool gB oc Hp HgB ce Hce ss sn e le m HT lv HE)) as SE.
      destruct k as [k | | g | n | ]; cbn [akv]; unfold ak_ok in H.
      - destruct k; cbn [karg_ok] in H; try discriminate H; try exact I; intros b o E; subst v2;
          rewrite (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ Hc) in Hev.
        + exact (selfv_sound XA4 G NB pool gB oc ss sn e le m HT _ _ Hev H b o eq_refl).
        + exact (proj1 (SE _ _ Hev) H b o eq_refl).
        + exact (slot_ex _ _ Hev H b o eq_refl).
        + destruct (SE _ _ Hev) as (Hn & Hpd & _). apply orb_true_iff in H as [H | H]; [ left; exact (Hn H b o eq_refl) | ].
          unfold cel_arg in H. destruct (pad ce ss a') as [d |].
          * apply andb_prop in H as [H K3]. apply andb_prop in H as [K1 K2]. apply Z.leb_le in K1, K2. apply negb_true_iff in K3.
            destruct (Hpd d eq_refl b o eq_refl) as (-> & ->).
            right. split; [ reflexivity | exists d; exact (conj eq_refl (conj K1 (conj K2 K3))) ].
          * destruct a'; try discriminate H.
            inv Hev; [ | match goal with Hl' : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl' end ].
            match goal with Hg : le ! _ = Some _ |- _ => exact (t_ce _ _ _ _ _ _ T _ _ Hg H b o eq_refl) end.
      - apply andb_prop in H as [Hty H]. destruct a'; try discriminate H.
        + destruct t; try discriminate H. apply andb_prop in H as [H1 H2]. apply negb_true_iff in H2.
          destruct (arr_glob _ _ _ _ _ H2 Hev) as (b & Sb & ->).
          exists i, b. split; [ exact (mem_i_true _ _ H1) | split; [ exact Sb | exact (cast_pp _ _ _ _ _ Hc Hty) ] ].
        + destruct t; try discriminate H.
          inv Hev; [ | match goal with Hl' : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl' end ].
          match goal with Hg : le ! _ = Some _ |- _ => destruct (t_b _ _ _ _ _ _ T _ _ Hg H) as (s & b & Hin & Sb & ->) end.
          exists s, b. split; [ exact Hin | split; [ exact Sb | exact (cast_pp _ _ _ _ _ Hc Hty) ] ].
      - apply andb_prop in H as [Hty H]. destruct a'; try discriminate H; [ destruct t; try discriminate H | destruct a'; try discriminate H ];
          apply andb_prop in H as [H1 H2]; apply negb_true_iff in H2; apply Pos.eqb_eq in H1; subst i;
          [ destruct (arr_glob _ _ _ _ _ H2 Hev) as (b & Sb & ->) | destruct (adr_glob _ _ _ _ H2 Hev) as (b & Sb & ->) ];
          (exists b; split; [ exact Sb | exact (cast_pp _ _ _ _ _ Hc Hty) ]).
      - apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
        destruct (cint a') as [k|] eqn:Ec; [ | discriminate H3 ]. apply Int.same_if_eq in H3. subst k.
        rewrite (proj2 (proj2 (SE _ _ Hev)) n Ec) in Hc.
        destruct (typeof a') as [|[] ? ? | | | | | | |]; try discriminate H1.
        destruct ty as [|sz sg ? | | | | | | |]; try discriminate H2. cbn [int_to] in H2. apply andb_prop in H2 as [H2 H4].
        apply Int.same_if_eq in H2. assert (E : sem_cast (Vint n) (Tint I32 s a) (Tint sz sg a0) m = Some (Vint (cast_int_int sz sg n)))
          by (destruct sz; try discriminate H4; reflexivity).
        rewrite E, H2 in Hc. injection Hc as <-. reflexivity.
      - intros b o E. subst v2. rewrite (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ Hc) in Hev.
        destruct (pad ce (ss ++ fst sf) a') as [d|] eqn:Ed; [ | discriminate H ].
        apply andb_prop in H as [H K3]. apply andb_prop in H as [K1 K2]. apply Z.leb_le in K1, K2. apply negb_true_iff in K3.
        assert (Ht : forall t v, le ! t = Some v -> mem_i t (ss ++ fst sf) = true -> slotv v).
        { intros t v Hg Hm. rewrite mem_i_app in Hm. apply orb_true_iff in Hm as [Hm | Hm];
            [ exact (ss_slot t v Hg Hm) | exact (t_fr _ _ _ _ _ _ T t v Hg Hm) ]. }
        destruct (proj1 (pad_ex _ Ht) _ _ Hev d Ed b o eq_refl) as (-> & o0 & Ho0 & ->).
        change OSZ with OW.OSZ in K2. destruct (slo_off o0 d Ho0 ltac:(lia)) as (j & Hj & Eo).
        split; [ reflexivity | exists j, d; auto ].
    Qed.
    Lemma largs_sound : forall al tys vargs ks, eval_exprlist G e le m al tys vargs ->
      l_args bset ce ss sn sf sb lv ks tys (map (sub kc) al) = true -> Forall2 akv ks vargs.
    Proof.
      intros al tys vargs ks H. revert ks. induction H as [| a bl ty tyl v1 v2 vl Hev Hc Hl' IH]; intros ks Hok;
        destruct ks as [| k ks]; cbn [map l_args] in Hok; try discriminate Hok; [ constructor | ].
      apply andb_prop in Hok as [Hk Hr]. constructor; [ exact (ak_sound k ty a v1 v2 Hk Hev Hc) | exact (IH ks Hr) ].
    Qed.
    Lemma tm_set : forall id v, l_free sb kc id = true ->
      (mem_i id ss = true -> SVv pool oc v) -> (mem_i id sn = true -> NPv XA4 G NB pool gB v) ->
      (mem_i id (fst sf) = true -> slotv v) -> (mem_i id (snd sf) = true -> CVv' v) -> Tm ss sn sf sb kc (PTree.set id v le).
    Proof.
      intros id v Hfr H1 H2 H3 H4. unfold l_free in Hfr. apply andb_prop in Hfr as [F1 F2]. apply negb_true_iff in F1.
      constructor.
      - intros t v' Hg. destruct (peq t id) as [-> | Ne]; [ rewrite PTree.gss in Hg; injection Hg as <-; split; assumption | ].
        rewrite PTree.gso in Hg by exact Ne. exact (HT t v' Hg).
      - intros t v' Hg Hm. destruct (peq t id) as [-> | Ne]; [ rewrite PTree.gss in Hg; injection Hg as <-; exact (H3 Hm) | ].
        rewrite PTree.gso in Hg by exact Ne. exact (t_fr _ _ _ _ _ _ T t v' Hg Hm).
      - intros t v' Hg Hm. destruct (peq t id) as [-> | Ne]; [ rewrite PTree.gss in Hg; injection Hg as <-; exact (H4 Hm) | ].
        rewrite PTree.gso in Hg by exact Ne. exact (t_ce _ _ _ _ _ _ T t v' Hg Hm).
      - intros t v' Hg Hm. destruct (peq t id) as [-> | Ne]; [ congruence | ].
        rewrite PTree.gso in Hg by exact Ne. exact (t_b _ _ _ _ _ _ T t v' Hg Hm).
      - intros t v' n Hg Hm. destruct (peq t id) as [-> | Ne]; [ rewrite Hm in F2; discriminate F2 | ].
        rewrite PTree.gso in Hg by exact Ne. exact (t_k _ _ _ _ _ _ T t v' n Hg Hm).
    Qed.
    Lemma set_sound : forall id a v, LInv m -> l_set ss sn sf sb kc lv id a = true -> eval_expr G e le m a v ->
      Tm ss sn sf sb kc (PTree.set id v le).
    Proof.
      intros id a v HI H Hev0. unfold l_set in H. apply andb_prop in H as [Hfr H].
      pose proof (proj1 (sub_ok kc e le m (t_k _ _ _ _ _ _ T)) _ _ Hev0) as Hev. set (a' := sub kc a) in *. clearbody a'. clear Hev0 a.
      unfold st_set in H. apply andb_prop in H as [H Hcl]. apply negb_true_iff in Hcl.
      apply andb_prop in H as [H Hfs]. apply andb_prop in H as [Hs Hn].
      apply tm_set; [ exact Hfr | | | | congruence ]; intros Hm.
      - rewrite Hm in Hs. cbn in Hs.
        destruct a'; cbn [selfdef] in Hs; try (eapply (selfv_sound XA4 G NB pool gB oc ss sn e le m HT); [ exact Hev | exact Hs ]).
        apply andb_prop in Hs as [Hs Hty]. apply andb_prop in Hs as [Hx Hlv]. apply Pos.eqb_eq in Hx. subst i. apply negb_true_iff in Hlv.
        assert (Ev : v = Vptr pool oc) by (eapply (gco_load XA4 G NB pool gB oc HgB); [ exact HE | exact Hlv | exact Hty | exact (i_co m HI) | exact Hev ]).
        rewrite Ev. intros b o E. injection E as <- <-. auto.
      - rewrite Hm in Hn. cbn in Hn. exact (proj1 (proj1 (s_eval XA4 G NB pool gB oc Hp HgB ce Hce ss sn e le m HT lv HE) _ _ Hev) Hn).
      - rewrite Hm in Hfs. cbn in Hfs. exact (slot_ex _ _ Hev Hfs).
    Qed.
  End EX.

  (* ---- the walk ---- *)
  Variable tab : atab.
  Variable rft : list ident.
  Definition l_good (fd : Clight.fundef) (ks : list ak) (rf : bool) : Prop :=
    (exists f ce, fd = Internal f /\ cext G ce /\ l_fun bset ce tab rft rf ks f = true) \/ l_sem fd ks rf.
  Hypothesis HTab : forall f ks, a_find f tab = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> l_good fd ks (mem_i f rft).

  Definition lP (e : env) (le : temp_env) (m : mem) (s : statement) (t : trace) (le' : temp_env) (m' : mem) (out : outcome) : Prop :=
    exec_stmt function_entry2 G e le m s t le' m' out /\
    forall ce ss sn sf sb kc lv rf, cext G ce -> l_chk bset ce tab rft ss sn sf sb kc lv rf s = true ->
      Tm ss sn sf sb kc le -> EI' lv e -> LInv m ->
      LInv m' /\ LRel m m' /\ Tm ss sn sf sb kc le' /\ (forall v ty, out = Out_return (Some (v, ty)) -> rf = true -> slotv v).
  Definition lF (m : mem) (fd : Clight.fundef) (vargs : list val) (t : trace) (m' : mem) (vres : val) : Prop :=
    eval_funcall function_entry2 G m fd vargs t m' vres /\
    forall ks rf, l_good fd ks rf -> Forall2 akv ks vargs -> LInv m -> LInv m' /\ LRel m m' /\ (rf = true -> slotv vres).

  Lemma undef_in : forall tms t v, (create_undef_temps tms) ! t = Some v -> In t (map fst tms).
  Proof.
    induction tms as [| [x ty] tms IH]; intros t v H; cbn [create_undef_temps map fst In] in *; [ rewrite PTree.gempty in H; discriminate H | ].
    destruct (peq t x) as [-> | Ne]; [ left; reflexivity | right ]. rewrite PTree.gso in H by exact Ne. exact (IH t v H).
  Qed.
  Lemma l_entry : forall ss sn sf sb kc ps ks tms vargs le, params_ok ss sn sf (map fst ps) (map proj ks) = true ->
    l_params sb kc (map fst ps) ks = true -> forallb (fun t => l_free sb kc (fst t)) tms = true ->
    Forall2 akv ks vargs -> bind_parameter_temps ps vargs (create_undef_temps tms) = Some le -> Tm ss sn sf sb kc le.
  Proof.
    intros ss sn sf sb kc ps ks tms vargs le Hpar Hlp Hfr Hva Hbp.
    assert (Hpt : forall t0 v, le ! t0 = Some v ->
              (mem_i t0 ss = true -> SVv pool oc v) /\ (mem_i t0 sn = true -> NPv XA4 G NB pool gB v)
              /\ (mem_i t0 (fst sf) = true -> slotv v) /\ (mem_i t0 (snd sf) = true -> CVv' v)
              /\ (mem_i t0 sb = true -> BV v) /\ (forall n, kc_find t0 kc = Some n -> v = Vint n)).
    { intros t0 v Hgt. destruct (ObjHelpersBodies.bind_get _ _ _ _ _ _ Hbp Hgt) as [Hu | (i & Hi & Hvi)].
      - pose proof (undef_in _ _ _ Hu) as Hin. apply in_map_iff in Hin as (p & <- & Hin).
        pose proof (proj1 (forallb_forall _ _) Hfr p Hin) as Fr. cbv beta in Fr. unfold l_free in Fr.
        apply andb_prop in Fr as [F1 F2]. apply negb_true_iff in F1.
        apply MtxfBody.create_undef_temps_get in Hu. subst v.
        split; [ | split; [ | split; [ | split; [ | split ] ] ] ]; try (intros _ b o E; discriminate E); [ congruence | ].
        intros n E. rewrite E in F2. discriminate F2.
      - destruct (PrintBodies.forall2_nth_l _ _ _ _ _ Hva Hvi) as (kk & Hkk).
        pose proof (PrintBodies.forall2_nth _ _ _ _ _ _ Hva Hkk Hvi) as Hkv.
        clear -Hpar Hlp Hi Hkk Hkv. revert i ks Hpar Hlp Hi Hkk.
        induction (map fst ps) as [| p qs IH]; intros i ks Hpar Hlp Hi Hkk; [ destruct i; discriminate Hi | ].
        destruct ks as [| k1 ks]; cbn [map params_ok l_params] in Hpar, Hlp; [ discriminate Hpar | ].
        apply andb_prop in Hpar as [Hpk Hr]. apply andb_prop in Hpk as [Hpk Hp4].
        apply andb_prop in Hpk as [Hpk Hp3]. apply andb_prop in Hpk as [Hp1 Hp2].
        apply andb_prop in Hlp as [Hlp Hlr]. apply andb_prop in Hlp as [Hp5 Hp6].
        destruct i as [| i]; cbn [nth_error] in Hi, Hkk; [ | exact (IH i ks Hr Hlr Hi Hkk) ].
        injection Hi as <-. injection Hkk as <-.
        split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
        * intros Hm. rewrite Hm in Hp1. destruct k1 as [[]| | | |]; try discriminate Hp1. exact Hkv.
        * intros Hm. rewrite Hm in Hp2. destruct k1 as [[]| | | |]; try discriminate Hp2. exact Hkv.
        * intros Hm. rewrite Hm in Hp3. destruct k1 as [[]| | | |]; try discriminate Hp3. exact Hkv.
        * intros Hm. rewrite Hm in Hp4. destruct k1 as [[]| | | |]; try discriminate Hp4. exact Hkv.
        * intros Hm. rewrite Hm in Hp5. destruct k1 as [[]| | | |]; try discriminate Hp5. exact Hkv.
        * intros n Hm. rewrite Hm in Hp6. destruct k1 as [[]| | | |]; try discriminate Hp6.
          apply Int.same_if_eq in Hp6. subst n0. exact Hkv. }
    constructor.
    - intros t v Hg. destruct (Hpt t v Hg) as (Q1 & Q2 & _). split; assumption.
    - intros t v Hg. exact (proj1 (proj2 (proj2 (Hpt t v Hg)))).
    - intros t v Hg. exact (proj1 (proj2 (proj2 (proj2 (Hpt t v Hg))))).
    - intros t v Hg. exact (proj1 (proj2 (proj2 (proj2 (proj2 (Hpt t v Hg)))))).
    - intros t v n Hg. exact (proj2 (proj2 (proj2 (proj2 (proj2 (Hpt t v Hg))))) n).
  Qed.

  Ltac chk H := unfold l_chk in H; cbn [SpawnBodies.sw_chk] in H.
  Ltac noret := let E := fresh in intros ? ? E; discriminate E.

  Lemma l_mutual :
    (forall e le m s t le' m' out, exec_stmt function_entry2 G e le m s t le' m' out -> lP e le m s t le' m' out) /\
    (forall m fd vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres -> lF m fd vargs t m' vres).
  Proof.
    apply (exec_stmt_funcall_ind function_entry2 G lP lF); unfold lP, lF.
    - (* Sskip *) intros e le m. split; [ constructor | ]. intros ce ss sn sf sb kc lv rf _ _ T _ HI.
      refine (conj HI (conj (rel_refl m) (conj T _))). noret.
    - (* Sassign *) intros e le m a1 a2 loc ofs bf v2 v m' Hl1 Hr Hc Ha. split; [ eapply exec_Sassign; eassumption | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. unfold l_store in Hchk.
      rewrite <- (sub_ty kc a1) in Ha.
      pose proof (proj2 (sub_ok kc e le m (t_k _ _ _ _ _ _ T)) _ _ _ _ Hl1) as Hl2.
      assert (D : DFR m m').
      { apply orb_true_iff in Hchk as [Hchk | Hm]; [ exact (d_store ce Hce ss sn sf sb kc lv e le m T HE _ _ _ _ _ _ _ Hchk Hl2 Ha) | ].
        refine (Mem.unchanged_on_implies _ _ _ _ (mst_store ce Hce lv e le m HE _ _ _ _ _ _ Hm Hl2 Ha) _). intros b z [(_ & N) | (-> & _)] _; [ exact N | exact (mo_pool z) ]. }
      destruct (d_inv m m' HI D) as (I' & R'). refine (conj I' (conj R' (conj T _))). noret.
    - (* Sset *) intros e le m id a v Hev. split; [ exact (exec_Sset _ _ _ _ _ _ _ _ Hev) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk.
      refine (conj HI (conj (rel_refl m) (conj (set_sound ce Hce ss sn sf sb kc lv e le m T HE id a v HI Hchk Hev) _))). noret.
    - (* Scall *) intros e le m optid a al targs tres cc vf vargs fd t m' vres Hcf Hev Hel Hff Hty _ IHf.
      split; [ exact (exec_Scall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcf Hev Hel Hff Hty (proj1 IHf)) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. unfold l_call in Hchk. apply andb_prop in Hchk as [Hc Ho].
      destruct a; try discriminate Hc. destruct t0; try discriminate Hc.
      apply andb_prop in Hc as [Hc Hof]. apply andb_prop in Hc as [Hlv Hk]. apply negb_true_iff in Hlv.
      cbn [typeof classify_fun] in Hcf. injection Hcf as <- <- <-.
      destruct (a_find i tab) as [ks|] eqn:Ef; [ | discriminate Hk ].
      assert (Hn : e ! i = None).
      { destruct (e ! i) as [[b0 tq]|] eqn:E; [ | reflexivity ]. destruct (proj1 HE _ _ _ E) as (_ & _ & H). congruence. }
      destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Hev Hn) as (b & Hs & ->).
      pose proof (HTab i ks Ef b fd Hs Hff) as Hg.
      pose proof (largs_sound ce Hce ss sn sf sb kc lv e le m T HE al _ vargs ks Hel Hk) as Hva.
      destruct (proj2 IHf ks (mem_i i rft) Hg Hva HI) as (I' & R' & Hres).
      refine (conj I' (conj R' (conj _ _))); [ | noret ].
      destruct optid as [tid|]; cbn [set_opttemp]; [ | exact T ].
      apply andb_prop in Ho as [Ho H2]. apply andb_prop in Ho as [H0 H1]. apply negb_true_iff in H1, H2.
      apply andb_prop in Hof as [Hof Hcl]. apply negb_true_iff in Hcl.
      apply (tm_set ss sn sf sb kc le T tid vres H0); intros Hm; try congruence.
      rewrite Hm in Hof. cbn in Hof. exact (Hres Hof).
    - (* Sbuiltin *) intros e le m optid ef al targs vargs t m' vres Hel Hext.
      split; [ exact (exec_Sbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ Hel Hext) | ].
      intros ce ss sn sf sb kc lv rf _ Hchk. chk Hchk. discriminate Hchk.
    - (* Sseq_1 *) intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out D1 (_ & IH1) D2 (_ & IH2).
      split; [ exact (exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ D1 D2) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. apply andb_prop in Hchk as [H1 H2].
      destruct (IH1 ce ss sn sf sb kc lv rf Hce H1 T HE HI) as (I1 & R1 & T1 & _).
      destruct (IH2 ce ss sn sf sb kc lv rf Hce H2 T1 HE I1) as (I2 & R2 & T2 & Q2).
      exact (conj I2 (conj (rel_trans _ _ _ R1 R2) (conj T2 Q2))).
    - (* Sseq_2 *) intros e le m s1 s2 t1 le1 m1 out D1 (_ & IH1) Hne. split; [ exact (exec_Sseq_2 _ _ _ _ _ _ _ _ _ _ _ D1 Hne) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. apply andb_prop in Hchk as [H1 _].
      exact (IH1 ce ss sn sf sb kc lv rf Hce H1 T HE HI).
    - (* Sifthenelse *) intros e le m a s1 s2 v1 b t le' m' out Hev Hbv D (_ & IH).
      split; [ exact (exec_Sifthenelse _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hev Hbv D) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. apply andb_prop in Hchk as [H1 H2].
      apply (IH ce ss sn sf sb kc lv rf Hce); [ destruct b; assumption | exact T | exact HE | exact HI ].
    - (* Sreturn None *) intros e le m. split; [ constructor | ]. intros ce ss sn sf sb kc lv rf _ _ T _ HI.
      refine (conj HI (conj (rel_refl m) (conj T _))). noret.
    - (* Sreturn Some *) intros e le m a v Hev. split; [ exact (exec_Sreturn_some _ _ _ _ _ _ _ Hev) | ].
      intros ce ss sn sf sb kc lv rf _ Hchk T _ HI. chk Hchk.
      refine (conj HI (conj (rel_refl m) (conj T _))). intros v0 ty E Hrf. injection E as <- _.
      unfold l_ret in Hchk. rewrite Hrf in Hchk. cbn [negb orb] in Hchk.
      exact (slot_ex ss sn sf sb kc e le m T _ _ (proj1 (sub_ok kc e le m (t_k _ _ _ _ _ _ T)) _ _ Hev) Hchk).
    - (* Sbreak *) intros e le m. split; [ constructor | ]. intros ce ss sn sf sb kc lv rf _ _ T _ HI.
      refine (conj HI (conj (rel_refl m) (conj T _))). noret.
    - (* Scontinue *) intros e le m. split; [ constructor | ]. intros ce ss sn sf sb kc lv rf _ _ T _ HI.
      refine (conj HI (conj (rel_refl m) (conj T _))). noret.
    - (* Sloop_stop1 *) intros e le m s1 s2 t le' m' out' out D (_ & IH) Hbr.
      split; [ exact (exec_Sloop_stop1 _ _ _ _ _ _ _ _ _ _ _ _ D Hbr) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. apply andb_prop in Hchk as [H1 _].
      destruct (IH ce ss sn sf sb kc lv rf Hce H1 T HE HI) as (I1 & R1 & T1 & Q1).
      refine (conj I1 (conj R1 (conj T1 _))). intros v ty E. subst out. inv Hbr. exact (Q1 v ty eq_refl).
    - (* Sloop_stop2 *) intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out D1 (_ & IH1) Hnc D2 (_ & IH2) Hbr.
      split; [ eapply exec_Sloop_stop2; [ exact D1 | exact Hnc | exact D2 | exact Hbr ] | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. apply andb_prop in Hchk as [H1 H2].
      destruct (IH1 ce ss sn sf sb kc lv rf Hce H1 T HE HI) as (I1 & R1 & T1 & _).
      destruct (IH2 ce ss sn sf sb kc lv rf Hce H2 T1 HE I1) as (I2 & R2 & T2 & Q2).
      refine (conj I2 (conj (rel_trans _ _ _ R1 R2) (conj T2 _))). intros v ty E. subst out. inv Hbr. exact (Q2 v ty eq_refl).
    - (* Sloop_loop *) intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out D1 (_ & IH1) Hnc D2 (_ & IH2) D3 (_ & IH3).
      split; [ eapply exec_Sloop_loop; [ exact D1 | exact Hnc | exact D2 | exact D3 ] | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. pose proof Hchk as Hchk'. chk Hchk. apply andb_prop in Hchk as [H1 H2].
      destruct (IH1 ce ss sn sf sb kc lv rf Hce H1 T HE HI) as (I1 & R1 & T1 & _).
      destruct (IH2 ce ss sn sf sb kc lv rf Hce H2 T1 HE I1) as (I2 & R2 & T2 & _).
      destruct (IH3 ce ss sn sf sb kc lv rf Hce Hchk' T2 HE I2) as (I3 & R3 & T3 & Q3).
      exact (conj I3 (conj (rel_trans _ _ _ (rel_trans _ _ _ R1 R2) R3) (conj T3 Q3))).
    - (* Sswitch *) intros e le m a t v n sl0 le1 m1 out Hev Hsw D (_ & IH).
      split; [ eapply exec_Sswitch; [ exact Hev | exact Hsw | exact D ] | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk.
      destruct (IH ce ss sn sf sb kc lv rf Hce (SpawnBodies.sw_chk_select _ _ _ _ _ _ Hchk) T HE HI) as (I1 & R1 & T1 & Q1).
      refine (conj I1 (conj R1 (conj T1 _))). intros v0 ty E. destruct out; cbn in E; try discriminate E. exact (Q1 v0 ty E).
    - (* internal *) intros m f vargs t e le1 le2 m1 m2 out vres m3 Hentry _ IHb Hor Hfree.
      assert (D : eval_funcall function_entry2 G m (Internal f) vargs t m3 vres)
        by (eapply eval_funcall_internal; [ exact Hentry | exact (proj1 IHb) | exact Hor | exact Hfree ]).
      split; [ exact D | ]. intros ks rf Hg Hva HI.
      destruct Hg as [(f' & ce & Ef & Hce & Hchk) | Hlf]; [ | exact (Hlf _ _ _ _ _ D Hva HI) ].
      injection Ef as <-. unfold l_fun in Hchk. destruct (sets_of XA4 (map proj ks) f) as [ss sn].
      set (sf := (fresh_of rft ss (map proj ks) f, kind_params KCel (map fst (fn_params f)) (map proj ks))) in Hchk.
      set (sb := map fst (sel is_ab (map fst (fn_params f)) ks)) in Hchk. set (kc := sel is_ai (map fst (fn_params f)) ks) in Hchk.
      clearbody sf sb kc.
      apply andb_prop in Hchk as [Hchk Hq3]. apply andb_prop in Hchk as [Hchk Hq2]. apply andb_prop in Hchk as [Hbd Hq1].
      inv Hentry.
      match goal with H : alloc_variables _ _ _ _ _ _ |- _ => rename H into Hav end.
      match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => rename H into Hbp end.
      destruct (d_inv m m1 HI (av_unch _ _ _ _ _ _ _ Hav)) as (I1 & R1).
      assert (HE : EI' (map fst (fn_vars f)) e).
      { split; [ | intros x Hx; exact (alloc_vars_has _ _ _ _ _ _ Hav x (mem_i_true _ _ Hx)) ].
        intros x b ty Hx. destruct (alloc_vars_fresh _ _ _ _ _ _ Hav x b ty Hx) as [Hq0 | (Hpl & Hin)];
          [ rewrite PTree.gempty in Hq0; discriminate Hq0 | ].
        assert (Hn : Ple NB b) by exact (Ple_trans _ _ _ (i_nb m HI) Hpl).
        split; [ intros E; subst b; exact (Plt_strict _ (Plt_Ple_trans _ _ _ (g_lt _ _ Hp) Hn)) | ].
        split; [ | exact (mem_i_in _ _ Hin) ].
        intros [E | (_ & Q & _)]; [ | exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q Hn)) ].
        subst b. exact (Plt_strict _ (Plt_Ple_trans _ _ _ (g_lt _ _ HgB) Hn)). }
      pose proof (l_entry ss sn sf sb kc _ ks _ vargs le1 Hq1 Hq2 Hq3 Hva Hbp) as T.
      destruct (proj2 IHb ce ss sn sf sb kc (map fst (fn_vars f)) rf Hce Hbd T HE I1) as (I2 & R2 & _ & Q2).
      assert (D3 : DFR m2 m3).
      { apply (fl_unch _ _ _ _ Hfree). intros b lo hi Hin i _ Hd. destruct (boe_in _ _ _ _ _ Hin) as (x & ty & Hx).
        destruct (proj1 HE _ _ _ Hx) as (Hq & Hq' & _). destruct Hd as [(E & _) | (E & _)]; [ exact (Hq' E) | exact (Hq E) ]. }
      destruct (d_inv m2 m3 I2 D3) as (I3 & R3).
      refine (conj I3 (conj (rel_trans _ _ _ (rel_trans _ _ _ R1 R2) R3) _)).
      intros Hrf b o E. subst vres.
      destruct out as [ | | | [[v' t']|] ]; cbn in Hor; try (destruct (fn_return f); try contradiction; discriminate Hor).
      destruct Hor as (_ & Hc). pose proof (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ Hc) as ->.
      exact (Q2 _ _ eq_refl Hrf b o eq_refl).
    - (* external *) intros m ef targs tres cc vargs t vres m' Hext.
      assert (D : eval_funcall function_entry2 G m (External ef targs tres cc) vargs t m' vres) by (eapply eval_funcall_external; exact Hext).
      split; [ exact D | ]. intros ks rf Hg Hva HI. destruct Hg as [(f' & ce & Ef & _) | Hlf]; [ discriminate Ef | ].
      exact (Hlf _ _ _ _ _ D Hva HI).
  Qed.

  Theorem l_fun_ok : forall fd ks rf, l_good fd ks rf -> l_sem fd ks rf.
  Proof. intros fd ks rf Hg m vargs t m' vres Hev Hva HI. exact (proj2 (proj2 l_mutual _ _ _ _ _ _ Hev) ks rf Hg Hva HI). Qed.
  Theorem l_stmt_ok : forall e le m s t le' m' out, exec_stmt function_entry2 G e le m s t le' m' out ->
    forall ce ss sn sf sb kc lv rf, cext G ce -> l_chk bset ce tab rft ss sn sf sb kc lv rf s = true ->
      Tm ss sn sf sb kc le -> EI' lv e -> LInv m -> LInv m' /\ LRel m m' /\ Tm ss sn sf sb kc le'.
  Proof.
    intros e le m s t le' m' out Hx ce ss sn sf sb kc lv rf Hce Hc T HE HI.
    destruct (proj2 (proj1 l_mutual _ _ _ _ _ _ _ _ Hx) ce ss sn sf sb kc lv rf Hce Hc T HE HI) as (A & B & C & _). auto.
  Qed.
End SOUND.

Lemma a_find_split : forall l (lf : atab) f ks, a_find f (map (fun c : ident * nat * list ak => let '(g, _, ks) := c in (g, ks)) l ++ lf) = Some ks ->
  (exists i, In (f, i, ks) l) \/ a_find f lf = Some ks.
Proof.
  intros l lf f ks. induction l as [| [[g i] k] l IH]; intros H; [ right; exact H | ].
  unfold a_find in H. cbn [map app find fst] in H. destruct (Pos.eqb g f) eqn:E.
  - apply Pos.eqb_eq in E. subst g. cbn in H. injection H as <-. left. exists i. left. reflexivity.
  - destruct (IH H) as [(j & Hj) | Hj]; [ left; exists j; right; exact Hj | right; exact Hj ].
Qed.
