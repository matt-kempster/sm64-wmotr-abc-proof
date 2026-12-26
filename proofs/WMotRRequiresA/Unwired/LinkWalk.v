(* ===================================================================== *)
(* LinkWalk (GOAL 2, toward ObjStep.ter_ctr_row; Unwired): the walk for    *)
(* bodies that SPAWN, carrying the object lists.                            *)
(*   LInv       what every spawn needs: rings, free list, graph links,      *)
(*              gObjectLists, the audio facts (an eviction), the spawned    *)
(*              scripts' first words, TABS                                  *)
(*   LRel       every global outside skipl (random state, mist table, the   *)
(*              lists, the sound state, the pool) is unchanged              *)
(*   spawn_leaf spawn_object_at_origin keeps both (ObjOrigin.origin_real,   *)
(*              pool full or not) and returns a slot                        *)
(*   l_mutual   a body the check l_fun accepts keeps both                   *)
(* No load-closed set: a store goes to a local, an allowed global, or a     *)
(* slot (running or spawned) off its link cells.                            *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool Permutation.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions object_helpers object_list_processor area math_util behavior_data.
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

(* type, graph links, ring links, collisionData: never stored to *)
Definition XL : list (Z * Z) := [(0, 2); (4, 20); (96, 104); (536, 540)].
Definition al4 : list ident := allow_n ++ [BO._sMistParticles].
Definition XA4 : option (list ident) := Some al4.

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
    | AG g => ptr_ty ty && match a with Evar x (Tarray _ _ _) => Pos.eqb x g && negb (mem_i x lv) | _ => false end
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
  Definition l_store (l r : expr) : bool := st_store XA4 XL ce lv ss sn sf OSZ (sub kc l) r.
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
  BD._bhvTenCoinsSpawn; BD._bhv1UpWalking; BD._bhv1UpRunningAway; BD._bhvSpawnedStar].
Lemma bset_ok : forallb (fun s => sp_scr s && existsb (Pos.eqb s) (map BhvVM.v_s BhvVM.vm_tab)) bset = true.
Proof. vm_compute. reflexivity. Qed.

Local Notation I n := (AI (Int.repr n)).
Definition any : ak := AK KAny.
Definition fr1 : ak := AK KFresh.
(* the leaves: proved by hand *)
Definition l_leaves : atab :=
  [(SPAWN, [any; any; any; AB]); (math_util._sqrtf, [any]);
   (math_util._mtxf_rotate_zxy_and_translate, [AM; any; any]);
   (BO._exclamation_box_spawn_contents, [AG BO._sExclamationBoxContents; any])].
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
  (BO._exclamation_box_act_4, 9, []);
  (object_helpers._obj_translate_local, 21, [fr1; I 6; I 44]);
  (object_helpers._obj_build_transform_from_pos_and_angle, 21, [fr1; any; any]);
  (object_helpers._obj_build_relative_transform, 21, [fr1]);
  (object_helpers._spawn_object_relative, 21, [any; any; any; any; any; any; AB]);
  (BO._spawn_coin_in_formation, 9, [any; any]); (BO._bhv_coin_formation_init, 9, [])
]%string%nat.
Definition ltab_of : atab := map (fun c => let '(g, _, ks) := c in (g, ks)) ltab ++ l_leaves.
Definition lrft : list ident := [SPAWN; object_helpers._spawn_object; object_helpers._spawn_object_relative].
Definition l_ent_ok (c : ident * nat * list ak) : bool :=
  let '(fid, i, ks) := c in
  match s_body fid i with Some (ce, f) => l_fun bset ce ltab_of lrft (mem_i fid lrft) ks f | None => false end.
Lemma ltab_ok : forallb l_ent_ok ltab = true.
Proof. vm_compute. reflexivity. Qed.

(* what the walk's frame says nothing about: the allowed globals, the pool,
   the lists, the sound state *)
Definition skipl : list ident := al4 ++ [POOL; OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode] ++ UnloadObj.ws_u.

(* ---------------------------------------------------------------------- *)
(* 3. Soundness.                                                            *)
(* ---------------------------------------------------------------------- *)
Section SOUND.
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
  Notation NB := (Genv.genv_next G).
  Notation PB' := (PB XA4 G NB pool gB).
  Notation TI' := (TI XA4 G NB pool gB oc).
  Notation EI' := (EI XA4 G NB pool gB).
  Notation CVv' := (CVv XA4 XL G NB pool gB oc OSZ).

  Lemma ne_g : forall x y b c, Genv.find_symbol G x = Some b -> Genv.find_symbol G y = Some c -> Pos.eqb x y = false -> b <> c.
  Proof. intros x y b c A B E. apply Pos.eqb_neq in E. exact (Genv.global_addresses_distinct G E A B). Qed.

  Definition SLO (o : ptrofs) : Prop := exists j, 0 <= j < OW.NSLOT /\ o = Ptrofs.repr (j * OW.OSZ).
  Definition slotv (v : val) : Prop := forall b o, v = Vptr b o -> b = pool /\ SLO o.
  Definition BV (v : val) : Prop := exists s b, In s bset /\ Genv.find_symbol G s = Some b /\ v = Vptr b Ptrofs.zero.
  Definition LK (z : Z) : Prop := exists j r, 0 <= j < OW.NSLOT /\ In r XL /\ j * OW.OSZ + fst r <= z < j * OW.OSZ + snd r.
  Definition DFP (b : block) (z : Z) : Prop := PB' b \/ (b = pool /\ LK z).
  Notation DFR := (Mem.unchanged_on DFP).
  Definition GK (b : block) (z : Z) : Prop := exists g, Genv.find_symbol G g = Some b /\ mem_i g skipl = false.
  Definition LRel (m m' : mem) : Prop := Mem.unchanged_on GK m m'.

  Record LInv (m : mem) : Prop := {
    i_nb : Ple NB (Mem.nextblock m);
    i_co : Mem.load Mint32 m gB 0 = Some (Vptr pool oc);
    i_go : Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero);
    i_ls : exists rs fs, OW.rings m pool la = Some rs /\ OW.free_list m pool fl = Some fs /\ NoDup (concat rs ++ fs);
    i_gf : OW.gfx_ok G pool m;
    i_au : FfWorld.aud_w G m;
    i_sc : forall s b, In s bset -> Genv.find_symbol G s = Some b -> exists w, Mem.load Mint32 m b 0 = Some (Vint w)
             /\ ObjMake.bhv_list w < 13 /\ ObjMake.bhv_list w <> 4 /\ ObjMake.bhv_list w <> 5 /\ ObjMake.bhv_list w <> 10;
    i_tb : TABS G m }.

  Lemma g_valid : forall m g b, Ple NB (Mem.nextblock m) -> Genv.find_symbol G g = Some b -> Mem.valid_block m b.
  Proof. intros m g b H S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) H). Qed.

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

  Lemma pb_glob : forall g b, Genv.find_symbol G g = Some b -> mem_i g al4 = false -> Pos.eqb g POOL = false -> PB' b.
  Proof.
    intros g b S E1 E2. right. cbn [XA4]. split; [ exact (ne_g _ _ _ _ S Hp E2) | split; [ exact (Genv.genv_symb_range _ _ S) | ] ].
    intros (x & Hx & Sx). assert (E : x = g) by (eapply Genv.genv_vars_inj; eassumption). subst x. exact (mem_i_false _ _ E1 Hx).
  Qed.
  Lemma mem_i_app : forall x l1 l2, mem_i x (l1 ++ l2) = mem_i x l1 || mem_i x l2.
  Proof. intros x l1 l2. unfold mem_i. apply existsb_app. Qed.
  Lemma skip_inv : forall g, mem_i g skipl = false -> mem_i g al4 = false /\ Pos.eqb g POOL = false
    /\ Pos.eqb g OLP._gObjectListArray = false /\ Pos.eqb g OLP._gFreeObjectList = false /\ Pos.eqb g area._gObjParentGraphNode = false
    /\ mem_i g UnloadObj.ws_u = false.
  Proof.
    intros g H. unfold skipl in H. rewrite !mem_i_app in H. apply orb_false_iff in H as [H1 H]. apply orb_false_iff in H as [H2 H3].
    cbn [mem_i existsb] in H2. repeat (apply orb_false_iff in H2 as [? H2]). auto 10.
  Qed.
  Lemma gk_dfp : forall b z, GK b z -> DFP b z.
  Proof. intros b z (g & S & E). destruct (skip_inv g E) as (E1 & E2 & _). left. exact (pb_glob g b S E1 E2). Qed.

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
    intros i _. exists g. split; assumption.
  Qed.
  Lemma rel_refl : forall m, LRel m m. Proof. intros m. apply Mem.unchanged_on_refl. Qed.
  Lemma rel_trans : forall m1 m2 m3, LRel m1 m2 -> LRel m2 m3 -> LRel m1 m3.
  Proof. intros m1 m2 m3 A B. exact (Mem.unchanged_on_trans _ _ _ _ A B). Qed.

  (* the invariant from its parts, the globals kept by LRel *)
  Lemma tabs_skip : forallb (fun t => negb (mem_i t skipl)) tab_l = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma bset_skip : forallb (fun t => negb (mem_i t skipl)) bset = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma aud_al4 : forallb (fun t => negb (mem_i t al4) && negb (Pos.eqb t POOL)) FfWorld.aud_ls_ids = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma fb_in : forall (h : ident -> bool) l x, forallb h l = true -> In x l -> h x = true.
  Proof. intros h l x H I. exact (proj1 (forallb_forall h l) H x I). Qed.

  Lemma inv_mk : forall m m', LInv m -> LRel m m' ->
    (exists rs fs, OW.rings m' pool la = Some rs /\ OW.free_list m' pool fl = Some fs /\ NoDup (concat rs ++ fs)) ->
    OW.gfx_ok G pool m' -> FfWorld.aud_w G m' -> LInv m'.
  Proof.
    intros m m' [N C O _ _ _ S T] R L' GF A. constructor; [ | | | exact L' | exact GF | exact A | | ].
    - exact (Ple_trans _ _ _ N (Mem.unchanged_on_nextblock _ _ _ R)).
    - rewrite (r_ld _ m m' _ _ _ N R HgB eq_refl). exact C.
    - rewrite (r_ld _ m m' _ _ _ N R Hgl eq_refl). exact O.
    - intros s b Hs Sb. destruct (S s b Hs Sb) as (w & L & W). exists w. split; [ | exact W ].
      rewrite (r_ld _ m m' s b _ N R Sb); [ exact L | ]. apply negb_true_iff. exact (fb_in _ _ s bset_skip Hs).
    - refine (tabs_keep G m m' _ T). intros b ch z (x & Hx & Sx). apply (r_ld _ m m' x b _ N R Sx).
      apply tab_l_eq in Hx. apply negb_true_iff. exact (fb_in _ _ x tabs_skip Hx).
  Qed.

  Lemma d_inv : forall m m', LInv m -> DFR m m' -> LInv m' /\ LRel m m'.
  Proof.
    intros m m' H U. assert (R : LRel m m') by exact (Mem.unchanged_on_implies _ _ _ _ U (fun b z Hz _ => gk_dfp b z Hz)).
    split; [ | exact R ]. destruct (i_ls m H) as (rs & fs & L1 & L2 & L3).
    pose proof (i_nb m H) as N.
    assert (Nl : pool <> la) by exact (ne_g _ _ _ _ Hp Hl eq_refl).
    assert (Nb : pool <> bpg) by exact (ne_g _ _ _ _ Hp Hb eq_refl).
    assert (Pl : forall i, DFP la i) by (intros i; left; exact (pb_glob _ _ Hl eq_refl eq_refl)).
    assert (Pf : forall i, DFP fl i) by (intros i; left; exact (pb_glob _ _ Hf eq_refl eq_refl)).
    assert (QR : forall j i, 0 <= j < OW.NSLOT -> j * OW.OSZ + OW.O_NEXT <= i < j * OW.OSZ + OW.O_PREV + 4 -> DFP pool i).
    { intros j i Hj Hi. right. split; [ reflexivity | ]. exists j, (96, 104). split; [ exact Hj | split; [ cbn; tauto | ] ].
      unfold OW.O_NEXT, OW.O_PREV in Hi. cbn [fst snd]. lia. }
    assert (QC : forall b z, ObjAlloc.GCELL pool bpg b z -> DFP b z).
    { intros b z [(-> & j & Hj & Hz) | (-> & Hz)]; [ | left; exact (pb_glob _ _ Hb eq_refl eq_refl) ].
      right. split; [ reflexivity | ]. exists j, (4, 20). split; [ exact Hj | split; [ cbn; tauto | ] ].
      unfold OW.G_PREV, OW.G_CHILD in Hz. cbn [fst snd]. lia. }
    apply (inv_mk m m' H R).
    - exists rs, fs. split; [ exact (ObjAlloc.rings_keep pool la DFP QR Pl _ m' _ Nl U L1) | split; [ | exact L3 ] ].
      exact (ObjAlloc.free_keep pool fl DFP QR Pf _ m' _ U L2).
    - apply (proj2 (ObjAlloc.gfx_at_iff pool bpg Nb G m' Hb)).
      exact (ObjAlloc.gfx_keep pool bpg DFP _ m' U QC (proj1 (ObjAlloc.gfx_at_iff pool bpg Nb G m Hb) (i_gf m H))).
    - refine (FfWorld.aud_w_unch G m m' _ (i_au m H)). intros b ch z (g & Hg & Sg).
      pose proof (fb_in _ _ g aud_al4 Hg) as E. cbv beta in E. apply andb_prop in E as [E1 E2]. apply negb_true_iff in E1, E2.
      exact (d_ld ch m m' g b z N U Sg E1 E2).
  Qed.

  (* ---- spawn_object_at_origin ---- *)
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

  Lemma spawn_leaf : forall b fd, Genv.find_symbol G SPAWN = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    l_sem fd [any; any; any; AB] true.
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev Hva H.
    assert (Efd : fd = Internal object_helpers.f_spawn_object_at_origin)
      by (refine (is_fn 21 _ _ _ _ _ Hs Hff); vm_compute; reflexivity).
    rewrite Efd in Hev. repeat match goal with Hx : Forall2 akv _ _ |- _ => inversion Hx; subst; clear Hx end.
    match goal with Hx : akv AB _ |- _ => destruct Hx as (s & bs & Hin & Sbs & ->) end.
    destruct (i_ls m H) as (rs & fs & L1 & L2 & L3). pose proof (i_nb m H) as N.
    destruct (i_sc m H s bs Hin Sbs) as (w & Lw & W13 & W4 & W5 & W10).
    destruct (ObjOrigin.origin_real lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ _ bs Ptrofs.zero w _ _ _
                L1 L2 L3 (i_gf m H) (i_go m H) Lw W13 W4 W5 W10
                (fun _ => conj (proj1 (AudioInv.aud_w_eq G m) (i_au m H)) N) Hev)
      as (m1 & rs1 & k & fs' & Tk & Hk & Ev & R' & F' & Gx & U & _).
    pose proof (FullPool.took_unch lp pool la fl bpg _ _ _ _ _ _ _ Tk) as U1.
    assert (GKA : forall x z, GK x z -> ObjAlloc.AKEEP pool la fl bpg x z /\ ObjCreate.KP pool (k * OW.OSZ) x z /\ ~ LsContract.gblk G UnloadObj.ws_u x).
    { intros x z (g & Sg & E). destruct (skip_inv g E) as (_ & E2 & E3 & E4 & E5 & E6).
      pose proof (ne_g _ _ _ _ Sg Hp E2) as N2. pose proof (ne_g _ _ _ _ Sg Hl E3) as N3.
      pose proof (ne_g _ _ _ _ Sg Hf E4) as N4. pose proof (ne_g _ _ _ _ Sg Hb E5) as N5.
      split; [ | split; [ left; exact N2 | ] ].
      - split; [ intros [(E' & _) | (E' & _)]; [ exact (N2 E') | exact (N5 E') ] | intros [(E' & _) | [E' | E']]; [ exact (N2 E') | exact (N3 E') | exact (N4 E') ] ].
      - intros (x0 & Hx0 & Sx0). assert (E0 : x0 = g) by (eapply Genv.genv_vars_inj; eassumption). subst x0. exact (mem_i_false _ _ E6 Hx0). }
    assert (R : LRel m m').
    { apply (rel_trans _ m1).
      - exact (Mem.unchanged_on_implies _ _ _ _ U1 (fun x z Hz _ => GKA x z Hz)).
      - refine (Mem.unchanged_on_implies _ _ _ _ U (fun x z Hz _ => _)). destruct (GKA x z Hz) as (A1 & A2 & _). split; assumption. }
    assert (N1 : Ple NB (Mem.nextblock m1)) by exact (Ple_trans _ _ _ N (Mem.unchanged_on_nextblock _ _ _ U1)).
    split; [ | split; [ exact R | ] ].
    2:{ intros _ b0 o0 E. rewrite Ev in E. injection E as <- <-. split; [ reflexivity | exists k; split; [ exact Hk | reflexivity ] ]. }
    assert (Len : List.length rs = OW.NLIST) by exact (proj1 (proj1 (ObjAlloc.rings_iff pool m la rs (ne_g _ _ _ _ Hp Hl eq_refl)) L1)).
    assert (Hi : (Z.to_nat (ObjMake.bhv_list w) < OW.NLIST)%nat).
    { change OW.NLIST with 13%nat. pose proof (Int.unsigned_range (ObjMake.idx_v w)). unfold ObjMake.bhv_list in *. lia. }
    apply (inv_mk m m' H R); [ | exact Gx | ].
    - eexists. eexists. split; [ exact R' | split; [ exact F' | ] ].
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
  Lemma sqrtf_leaf : forall b fd, Genv.find_symbol G math_util._sqrtf = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    l_sem fd [any] false.
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev _ H. rewrite (MtxfBody.sqrtf_memid lp H12 Hsq b fd m vargs t m' vres Hs Hff Hev).
    split; [ exact H | split; [ apply rel_refl | discriminate ] ].
  Qed.
End SOUND.
