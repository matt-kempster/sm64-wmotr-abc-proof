(* ======================================================================= *)
(* DrawMenuKeep.v (unwired: waits for the drawing calls in the frame,        *)
(* docs/drawing-plan.md) -- a call of a menu, dialog, cutscene-text or        *)
(* credits function keeps the cells HeightFrame.seg_rest_spec names, and all  *)
(* of Mario's state but numLives (byte 173), which no clause of the           *)
(* invariant reads (LivesKeep.lives_keep).                                    *)
(*   rest_cells11  HoldRest.rest_cells with bit 11 alone of                   *)
(*                 gCameraMovementFlags, as on branch native-parts (38b5ab16): *)
(*                 once that is merged, delete it and use HoldRest's           *)
(*   MOff          what the walk does not know, as DrawKeep.Off                *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require mario level_update object_list_processor camera surface_load platform_displacement save_file behavior_data ingame_menu
  mario_actions_cutscene game_init.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require ObjWorld HoldRest BuddyGeo PlatformKeep.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawHud DrawMenu DrawPin.
Import ListNotations.
Local Open Scope Z_scope.
Module OLP := object_list_processor.
Set Default Timeout 60.

Definition rest_globals11 : list ident := [
  OLP._gTimeStopState; platform_displacement._gMarioPlatform; mario._gMarioState; OLP._gMarioObject; OLP._gObjectListArray;
  save_file._gCurrSaveFileNum; save_file._gCurrCourseNum; save_file._gSaveBuffer;
  camera._gCamera; camera._gCutsceneTimer; camera._sCutsceneShot; camera._sObjectCutscene; camera._gRecentCutscene;
  surface_load._sSurfaceNodePool; surface_load._sSurfacePool; surface_load._gStaticSurfacePartition; surface_load._gDynamicSurfacePartition;
  behavior_data._bhvBowserCourseRedCoinStar;
  level_update._sCurrPlayMode; level_update._sWarpDest].
Record rest_cells11 (lp : Clight.program) (bm : block) (m m' : mem) : Prop := {
  rc_glob : forall id b, In id rest_globals11 -> Genv.find_symbol (lp_ge lp) id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z;
  rc_st : Mem.load Mint16unsigned m' bm 24 = Mem.load Mint16unsigned m bm 24;
  rc_x : Mem.load Mfloat32 m' bm 60 = Mem.load Mfloat32 m bm 60;
  rc_z : Mem.load Mfloat32 m' bm 68 = Mem.load Mfloat32 m bm 68;
  rc_cut : forall bg b o, Genv.find_symbol (lp_ge lp) camera._gCamera = Some bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) ->
    Mem.load Mint8unsigned m' b (Ptrofs.unsigned o + 48) = Mem.load Mint8unsigned m b (Ptrofs.unsigned o + 48);
  rc_slot : forall pool, Genv.find_symbol (lp_ge lp) OLP._gObjectPool = Some pool -> forall ch k d a b, In (a, b) HoldRest.slot_cells -> a <= d ->
    d + size_chunk ch <= b -> Mem.load ch m' pool (k * 608 + d) = Mem.load ch m pool (k * 608 + d);
  rc_sub : forall pool, Genv.find_symbol (lp_ge lp) OLP._gObjectPool = Some pool -> forall k,
    Mem.load Mint32 m' pool (k * 608 + 400) = Mem.load Mint32 m pool (k * 608 + 400);
  rc_thr : forall pool, Genv.find_symbol (lp_ge lp) OLP._gObjectPool = Some pool -> forall k,
    Mem.load Mint32 m' pool (k * 608 + 80) = Mem.load Mint32 m pool (k * 608 + 80)
    \/ Mem.load Mint32 m' pool (k * 608 + 80) = Some (Vint Int.zero);
  rc_surf : forall P no so, ObjWorld.gcell (lp_ge lp) surface_load._sSurfaceNodePool Mint32 (Vptr P no) m ->
    ObjWorld.gcell (lp_ge lp) surface_load._sSurfacePool Mint32 (Vptr P so) m ->
    forall ch z, ObjWorld.pool_rng no so ch z -> Mem.load ch m' P z = Mem.load ch m P z;
  rc_gfx : BuddyGeo.gfx_ok (lp_ge lp) m -> BuddyGeo.gfx_ok (lp_ge lp) m';
  rc_flg : forall b, Genv.find_symbol (lp_ge lp) camera._gCameraMovementFlags = Some b -> forall f, Mem.load Mint16signed m b 0 = Some (Vint f) ->
    exists f', Mem.load Mint16signed m' b 0 = Some (Vint f') /\ Int.testbit f' 11 = Int.testbit f 11 }.

Section KEEP.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable bm : block.
  Variable SR0 : block -> Z -> Prop.
  Variable JX0 : mem -> Prop.
  Notation SRM := (SRm lp bm SR0).
  Notation JXM := (JXm lp bm).

  Definition keptm : list ident := OLP._gObjectPool :: rest_globals11.
  Definition own : list ident := camera._gCameraMovementFlags :: level_update._gMarioStates :: WGm ++ PGm.
  Definition no_static (b : block) : Prop := forall g, In g own -> Genv.find_symbol ge g <> Some b.
  Record MOff (m : mem) : Prop := {
    o_val : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b;
    o_bm : Genv.find_symbol ge level_update._gMarioStates = Some bm;
    o_sr : forall g b z, In g (camera._gCameraMovementFlags :: level_update._gMarioStates :: keptm) -> Genv.find_symbol ge g = Some b -> ~ SR0 b z;
    o_cam : forall bg b o, Genv.find_symbol ge camera._gCamera = Some bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) ->
      Mem.valid_block m b /\ no_static b /\ ~ SR0 b (Ptrofs.unsigned o + 48);
    o_surf : forall P no so, ObjWorld.gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m ->
      ObjWorld.gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m ->
      Mem.valid_block m P /\ no_static P /\ (forall ch z i, ObjWorld.pool_rng no so ch z -> z <= i < z + size_chunk ch -> ~ SR0 P i) }.

  Lemma keptm_ok : disj keptm own = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma bm_own : disj [level_update._gMarioStates] (camera._gCameraMovementFlags :: WGm ++ PGm) = true.
  Proof. vm_compute. reflexivity. Qed.

  Section STEP.
    Variables m m' : mem.
    Hypothesis HO : MOff m.
    Hypothesis HR : Rel lp WP WGm PGm [] m SRM (JXM m JX0) m m'.

    Lemma ld_off : forall ch b z, Mem.valid_block m b -> (forall g, In g (WGm ++ PGm) -> Genv.find_symbol ge g <> Some b) ->
      (forall i, z <= i < z + size_chunk ch -> ~ SRM b i) -> Mem.load ch m' b z = Mem.load ch m b z.
    Proof.
      intros ch b z V N S. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 HR) V). intros i Hi. split; [ exact V | split; [ | exact (S i Hi) ] ].
      split.
      - intros [ (g & G & E) | F ]; [ exact (N g (in_or_app _ _ _ (or_introl G)) E) | exact (F V) ].
      - intros (g & G & E). exact (N g (in_or_app _ _ _ (or_intror G)) E).
    Qed.
    Lemma ld_eq : forall ch b z, Mem.valid_block m b -> no_static b -> (forall i, z <= i < z + size_chunk ch -> ~ SR0 b i) ->
      Mem.load ch m' b z = Mem.load ch m b z.
    Proof.
      intros ch b z V N S. apply (ld_off _ _ _ V); [ intros g G; exact (N g (or_intror (or_intror G))) | ].
      intros i Hi [ X | [ X | (-> & _) ] ]; [ exact (S i Hi X) | exact (N _ (or_introl eq_refl) X) | exact (N _ (or_intror (or_introl eq_refl)) (o_bm _ HO)) ].
    Qed.
    Lemma kept_ld : forall g b ch z, In g keptm -> Genv.find_symbol ge g = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
    Proof.
      intros g b ch z G S. apply ld_eq; [ exact (o_val _ HO _ _ S) | | intros i _; exact (o_sr _ HO _ _ _ (or_intror (or_intror G)) S) ].
      intros g' G' S'. exact (disj_ne lp _ _ _ _ _ keptm_ok G G' S S').
    Qed.
    (* all of Mario's state but numLives *)
    Theorem menu_bm : forall ch z, z + size_chunk ch <= 173 \/ 174 <= z -> Mem.load ch m' bm z = Mem.load ch m bm z.
    Proof.
      intros ch z A. pose proof (o_bm _ HO) as Sb. apply (ld_off _ _ _ (o_val _ HO _ _ Sb)).
      - intros g G S. exact (disj_ne lp _ _ _ _ _ bm_own (or_introl eq_refl) (or_intror G) Sb S).
      - intros i Hi [ X | [ X | (_ & ->) ] ]; [ exact (o_sr _ HO _ _ _ (or_intror (or_introl eq_refl)) Sb X) | | lia ].
        exact (disj_ne lp _ _ _ _ _ bm_own (or_introl eq_refl) (or_introl eq_refl) Sb X).
    Qed.

    Theorem menu_rest_cells : rest_cells11 lp bm m m'.
    Proof.
      constructor.
      - intros id b I S ch z. exact (kept_ld _ _ _ _ (or_intror I) S).
      - apply menu_bm. cbn. lia.
      - apply menu_bm. cbn. lia.
      - apply menu_bm. cbn. lia.
      - intros bg b o S L. destruct (o_cam _ HO _ _ _ S L) as (V & N & X). apply (ld_eq _ _ _ V N).
        intros i Hi. cbn in Hi. replace i with (Ptrofs.unsigned o + 48) by lia. exact X.
      - intros pool S ch k d a b _ _ _. exact (kept_ld _ _ _ _ (or_introl eq_refl) S).
      - intros pool S k. exact (kept_ld _ _ _ _ (or_introl eq_refl) S).
      - intros pool S k. left. exact (kept_ld _ _ _ _ (or_introl eq_refl) S).
      - intros P no so A B ch z Z. destruct (o_surf _ HO _ _ _ A B) as (V & N & S). apply (ld_eq _ _ _ V N).
        intros i Hi. exact (S _ _ _ Z Hi).
      - intros (bpe & bg & o & S1 & S2 & _).
        destruct (i_pg _ _ _ _ _ _ _ (proj1 HR) game_init._gGfxPoolEnd bpe ltac:(right; left; reflexivity) S1) as (v & Lv & g & b & o' & G & S & ->).
        destruct G as [ <- | [] ]. exists bpe, b, o'. split; [ exact S1 | split; [ exact S | exact Lv ] ].
      - intros b S f L. exact (proj1 (proj2 (i_jx _ _ _ _ _ _ _ (proj1 HR))) b f S L).
    Qed.
    Theorem menu_plat_still : PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp m'.
    Proof.
      intros H bp v S L.
      rewrite (kept_ld platform_displacement._gMarioPlatform bp _ _ ltac:(right; right; left; reflexivity) S) in L.
      destruct (H bp v S L) as [ E | (pb & po & E & Sp & F & Al) ]; [ left; exact E | right ].
      exists pb, po. split; [ exact E | split; [ exact Sp | split; [ | exact Al ] ] ]. intros k K.
      specialize (F k K). cbn [Mem.loadv] in *. rewrite (kept_ld OLP._gObjectPool pb _ _ ltac:(left; reflexivity) Sp). exact F.
    Qed.
  End STEP.

  Definition menu_kept (m m' : mem) : Prop :=
    Rel lp WP WGm PGm [] m SRM (JXM m JX0) m m' /\ rest_cells11 lp bm m m'
    /\ (forall ch z, z + size_chunk ch <= 173 \/ 174 <= z -> Mem.load ch m' bm z = Mem.load ch m bm z)
    /\ (Mem.valid_block m bm -> Mem.valid_block m' bm)
    /\ (PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp m').

  Hypothesis Hcs : forall id co, (prog_comp_env ingame_menu.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hres : forall id r, In (id, r) (PIN ++ Tm) ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (r_f r)).
  (* the matrix and sound calls *)
  Definition sp0_ok (m0 : mem) : Prop := forall fid cs b fd m vs t m' v, In (fid, cs) SP0 -> Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> Inv lp WP PGm [] m0 JX0 m -> Forall2 (acl lp WGm m0) cs vs ->
    eval_funcall function_entry2 ge m fd vs t m' v -> Rel lp WP WGm PGm [] m0 SR0 JX0 m m'.

  Theorem draw_menu_call : forall id r b fd m vs t m' v,
    MOff m -> MS lp bm m -> sp0_ok m ->
    (forall x x', Mem.unchanged_on (fun b z => R lp WGm PGm m b z /\ ~ SX lp bm b z) x x' -> JX0 x -> JX0 x') ->
    In (id, r) Tm -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> Forall2 (acl lp WGm m) (row_cl r) vs ->
    Inv lp WP PGm [] m JX0 m -> eval_funcall function_entry2 ge m fd vs t m' v -> menu_kept m m'.
  Proof.
    intros id r b fd m vs t m' v HO HM Hsp Hjx I S F A HI E.
    assert (HR : Rel lp WP WGm PGm [] m SRM (JXM m JX0) m m').
    { refine (menu_call lp bm m SR0 JX0 (o_val _ HO) (o_bm _ HO) Hcs _ Hjx Hsp Hres id r b fd m vs t m' v I S F A _ E).
      - intros g b' z G Sg. refine (o_sr _ HO g b' z _ Sg). destruct G as [ <- | [ <- | [] ] ]; [ left; reflexivity | right; right; right; right; right; left; reflexivity ].
      - destruct HI as [ N P G J ]. constructor; [ exact N | exact P | exact G | ]. split; [ exact J | split; [ | exact HM ] ].
        intros b' f _ L. exists f. split; [ exact L | reflexivity ]. }
    split; [ exact HR | split; [ exact (menu_rest_cells _ _ HO HR) | split; [ exact (menu_bm _ _ HO HR) | split; [ | exact (menu_plat_still _ _ HO HR) ] ] ] ].
    intros V. exact (Plt_Ple_trans _ _ _ V (Mem.unchanged_on_nextblock _ _ _ (proj2 HR))).
  Qed.

  (* the three calls of the frame: no arguments *)
  Corollary draw_menu_frame : forall id b fd m t m' v,
    In id [ingame_menu._render_menus_and_dialogs; ingame_menu._do_cutscene_handler; mario_actions_cutscene._print_displaying_credits_entry] ->
    MOff m -> MS lp bm m -> sp0_ok m ->
    (forall x x', Mem.unchanged_on (fun b z => R lp WGm PGm m b z /\ ~ SX lp bm b z) x x' -> JX0 x -> JX0 x') ->
    Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    Inv lp WP PGm [] m JX0 m -> eval_funcall function_entry2 ge m fd [] t m' v -> menu_kept m m'.
  Proof.
    intros id b fd m t m' v G HO HM Hsp Hjx S F HI E.
    assert (X : exists r, In (id, r) Tm /\ row_cl r = []).
    { destruct G as [ <- | [ <- | [ <- | [] ] ] ]; eexists; (split; [ unfold Tm; repeat (first [ left; reflexivity | right ]) | reflexivity ]). }
    destruct X as (r & I & C). refine (draw_menu_call id r b fd m [] t m' v HO HM Hsp Hjx I S F _ HI E). rewrite C. constructor.
  Qed.
End KEEP.
