(* ======================================================================= *)
(* DrawKeep.v (unwired: waits for the drawing calls in the frame,            *)
(* docs/drawing-plan.md) -- a step that DrawWalk allows keeps the cells      *)
(* HeightFrame.seg_rest_spec names.                                          *)
(*   Off  what the walk does not know: the text labels' bytes (SR) are off   *)
(*        those cells, and the camera and the surfaces are not in a drawing  *)
(*        static's own block.  They share the main pool's block with the     *)
(*        labels, so for them it is ranges.                                   *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require mario level_update object_list_processor camera surface_load platform_displacement buffers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require ObjWorld HoldRest BuddyGeo PlatformKeep.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawHud.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Section KEEP.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable SR : block -> Z -> Prop.
  Variable JX : mem -> Prop.
  Variable bm : block.

  Definition kept : list ident := level_update._gMarioStates :: object_list_processor._gObjectPool :: level_update._sCurrPlayMode :: HoldRest.rest_globals.
  (* not the block of a global the drawing code writes *)
  Definition no_static (b : block) : Prop := forall g, In g (WG ++ PG) -> Genv.find_symbol ge g <> Some b.
  Record Off (m : mem) : Prop := {
    o_val : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b;
    o_bm : Genv.find_symbol ge level_update._gMarioStates = Some bm;
    o_sr : forall g b z, In g kept -> Genv.find_symbol ge g = Some b -> ~ SR b z;
    o_cam : forall bg b o, Genv.find_symbol ge camera._gCamera = Some bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) ->
      Mem.valid_block m b /\ no_static b /\ ~ SR b (Ptrofs.unsigned o + 48);
    o_surf : forall P no so, ObjWorld.gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m ->
      ObjWorld.gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m ->
      Mem.valid_block m P /\ no_static P /\ (forall ch z i, ObjWorld.pool_rng no so ch z -> z <= i < z + size_chunk ch -> ~ SR P i) }.

  Lemma kept_ok : disj kept (WG ++ PG) = true.
  Proof. vm_compute. reflexivity. Qed.

  Section STEP.
    Variables m m' : mem.
    Hypothesis HO : Off m.
    Hypothesis HR : Rel lp WP WG PG NG m SR JX m m'.

    Lemma ld_eq : forall ch b z, Mem.valid_block m b -> no_static b -> (forall i, z <= i < z + size_chunk ch -> ~ SR b i) ->
      Mem.load ch m' b z = Mem.load ch m b z.
    Proof.
      intros ch b z V N S. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 HR) V). intros i Hi. split; [ exact V | split; [ | exact (S i Hi) ] ].
      split.
      - intros [ (g & G & E) | F ]; [ exact (N g (in_or_app _ _ _ (or_introl G)) E) | exact (F V) ].
      - intros (g & G & E). exact (N g (in_or_app _ _ _ (or_intror G)) E).
    Qed.
    Lemma kept_ld : forall g b ch z, In g kept -> Genv.find_symbol ge g = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
    Proof.
      intros g b ch z G S. apply ld_eq; [ exact (o_val _ HO _ _ S) | | intros i _; exact (o_sr _ HO _ _ _ G S) ].
      intros g' G' S'. exact (disj_ne lp _ _ _ _ _ kept_ok G G' S S').
    Qed.
    Lemma bm_ld : forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z.
    Proof. intros ch z. exact (kept_ld _ _ _ _ ltac:(left; reflexivity) (o_bm _ HO)). Qed.

    Theorem draw_rest_cells : HoldRest.rest_cells lp bm m m'.
    Proof.
      constructor; intros.
      - exact (kept_ld _ _ _ _ ltac:(right; right; right; eassumption) ltac:(eassumption)).
      - apply bm_ld.
      - apply bm_ld.
      - apply bm_ld.
      - destruct (o_cam _ HO _ _ _ ltac:(eassumption) ltac:(eassumption)) as (V & N & S). apply (ld_eq _ _ _ V N).
        intros i Hi. cbn in Hi. replace i with (Ptrofs.unsigned o + 48) by lia. exact S.
      - exact (kept_ld _ _ _ _ ltac:(right; left; reflexivity) ltac:(eassumption)).
      - exact (kept_ld _ _ _ _ ltac:(right; left; reflexivity) ltac:(eassumption)).
      - left. exact (kept_ld _ _ _ _ ltac:(right; left; reflexivity) ltac:(eassumption)).
      - destruct (o_surf _ HO _ _ _ ltac:(eassumption) ltac:(eassumption)) as (V & N & S). apply (ld_eq _ _ _ V N).
        intros i Hi. exact (S _ _ _ ltac:(eassumption) Hi).
      - destruct H as (bpe & bg & o & S1 & S2 & _).
        destruct (i_pg _ _ _ _ _ _ _ (proj1 HR) game_init._gGfxPoolEnd bpe ltac:(right; left; reflexivity) S1) as (v & Lv & g & b & o' & G & S & ->).
        destruct G as [ <- | [] ]. exists bpe, b, o'. split; [ exact S1 | split; [ exact S | exact Lv ] ].
      - rewrite (kept_ld level_update._sCurrPlayMode b _ _ ltac:(right; right; left; reflexivity) ltac:(assumption)). assumption.
    Qed.
    Theorem draw_plat_still : PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp m'.
    Proof.
      intros H bp v S L.
      rewrite (kept_ld platform_displacement._gMarioPlatform bp _ _ ltac:(right; right; right; right; left; reflexivity) S) in L.
      destruct (H bp v S L) as [ E | (pb & po & E & Sp & F & Al) ]; [ left; exact E | right ].
      exists pb, po. split; [ exact E | split; [ exact Sp | split; [ | exact Al ] ] ]. intros k K.
      specialize (F k K). cbn [Mem.loadv] in *. rewrite (kept_ld object_list_processor._gObjectPool pb _ _ ltac:(right; left; reflexivity) Sp). exact F.
    Qed.
    Theorem draw_valid : Mem.valid_block m bm -> Mem.valid_block m' bm.
    Proof. intros V. exact (Plt_Ple_trans _ _ _ V (Mem.unchanged_on_nextblock _ _ _ (proj2 HR))). Qed.
  End STEP.

  (* a call of any function of the table, on a program that resolves the table's names *)
  Theorem draw_call : forall id r b fd m vs t m' v,
    Off m ->
    (forall i q, In (i, q) T -> exists bi, Genv.find_symbol ge i = Some bi /\ Genv.find_funct ge (Vptr bi Ptrofs.zero) = Some (Internal (r_f q))) ->
    (forall x x', Mem.unchanged_on (R lp WG PG m) x x' -> JX x -> JX x') ->
    (forall fid cs bf fd1 x ws t1 x' w, In (fid, cs) SP -> Genv.find_symbol ge fid = Some bf -> Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some fd1 ->
       Inv lp WP PG NG m JX x -> Forall2 (acl lp WG m) cs ws -> eval_funcall function_entry2 ge x fd1 ws t1 x' w -> Rel lp WP WG PG NG m SR JX x x') ->
    In (id, r) T -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> Forall2 (acl lp WG m) (row_cl r) vs ->
    Inv lp WP PG NG m JX m -> eval_funcall function_entry2 ge m fd vs t m' v ->
    Rel lp WP WG PG NG m SR JX m m' /\ HoldRest.rest_cells lp bm m m' /\ (forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z)
    /\ (PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp m').
  Proof.
    intros id r b fd m vs t m' v HO Hres Hjx Hsp I S F A HI E.
    assert (HR : Rel lp WP WG PG NG m SR JX m m').
    { refine (proj1 (call_ok lp WP WG PG NG SP T m SR JX (o_val _ HO) _ _ _ _ Hjx T_chk Hres Hsp id r b fd m vs t m' v I S F A HI E)); vm_compute; reflexivity. }
    split; [ exact HR | split; [ exact (draw_rest_cells _ _ HO HR) | split; [ exact (bm_ld _ _ HO HR) | exact (draw_plat_still _ _ HO HR) ] ] ].
  Qed.
End KEEP.
