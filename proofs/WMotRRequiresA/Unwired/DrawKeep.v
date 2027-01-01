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
From SM64.Generated Require print memory libultra_guOrthoF libultra_osViSwapBuffer mario level_update object_list_processor camera surface_load platform_displacement buffers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require ObjWorld HoldRest BuddyGeo PlatformKeep.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawHud DrawPool DrawLabels DrawText DrawRender DrawVi.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Section KEEP.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable SR : block -> Z -> Prop.
  Variable JX : mem -> Prop.
  Variable bm : block.

  Definition kept : list ident := level_update._gMarioStates :: object_list_processor._gObjectPool :: camera._gCameraMovementFlags :: HoldRest.rest_globals.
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
      - exists f. rewrite (kept_ld camera._gCameraMovementFlags b _ _ ltac:(right; right; left; reflexivity) ltac:(eassumption)). split; [ eassumption | reflexivity ].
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

End KEEP.

(* what the frame calls: the table, and what DrawText, DrawRender and DrawVi do by hand *)
Definition CL : list (ident * (Clight.function * list acls)) := map (fun p => (fst p, (r_f (snd p), row_cl (snd p)))) T ++ [
  (print._print_text, (print.f_print_text, [Any; Any; At STR])); (print._print_text_fmt_int, (print.f_print_text_fmt_int, [Any; Any; At STRF; Any]));
  (print._render_text_labels, (print.f_render_text_labels, []));
  (game_init._osViSwapBuffer, (libultra_osViSwapBuffer.f_osViSwapBuffer, [Any]))].

Section CALL.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Hypothesis Hcs : forall id co, (prog_comp_env surface_load.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hcm : forall id co, (prog_comp_env SM64.Generated.memory.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hcp : forall id co, (prog_comp_env SM64.Generated.print.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hbd : forall g f, In (g, f) (BD ++ map (fun p => (fst p, fst (snd p))) CL) ->
    exists b, Genv.find_symbol ge g = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f).
  Hypothesis Hex : forall g, In g own -> exists b, Genv.find_symbol ge g = Some b.
  Variables (pb bm : block) (pa N : Z).
  Hypothesis Hr : 0 <= pa /\ 0 <= N /\ pa + 16 + N <= 4294967295.
  Hypothesis Npa : forall g, In g (own ++ WG ++ PG ++ NG) -> Genv.find_symbol ge g <> Some pb.
  Variable m0 : mem.
  Notation SR := (SR lp pb pa N).
  Notation JX := (JX lp pb pa N).
  Notation IV := (Inv lp WP PG NG m0 JX).
  Notation RL := (Rel lp WP WG PG NG m0 SR JX).
  Hypothesis HO : Off lp SR bm m0.
  Hypothesis Vp : Mem.valid_block m0 pb.
  Hypothesis Hsp : forall fid cs b fd m vs t m' v, In (fid, cs) SP -> Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    IV m -> Forall2 (acl lp WG m0) cs vs -> eval_funcall function_entry2 ge m fd vs t m' v -> RL m m'.

  Hypothesis Nvi : Genv.find_symbol ge libultra_osViSwapBuffer.___osViNext <> Some pb.
  Notation VI := (vi_ok lp).
  Definition JV (m : mem) : Prop := JX m /\ VI m.
  Lemma vi_sr : forall b z, Genv.find_symbol ge libultra_osViSwapBuffer.___osViNext = Some b -> ~ SR b z.
  Proof.
    intros b z S [ (-> & _) | [ X | X ] ]; [ exact (Nvi S) | | ];
      pose proof (Genv.genv_vars_inj _ _ _ S X) as E; vm_compute in E; discriminate E.
  Qed.
  Lemma vk : forall m m', Mem.unchanged_on (Q lp WG PG m0 SR) m m' -> VI m -> VI m'.
  Proof. exact (vi_keep lp m0 SR (o_val _ _ _ _ HO) vi_sr). Qed.
  Lemma iv_dn : forall m, Inv lp WP PG NG m0 JV m -> IV m /\ VI m.
  Proof. intros m [ A B C (D & E) ]. split; [ constructor; assumption | exact E ]. Qed.
  Lemma iv_up : forall m, IV m -> VI m -> Inv lp WP PG NG m0 JV m.
  Proof. intros m [ A B C D ] E. constructor; try assumption. split; assumption. Qed.
  Lemma rl_up : forall m m', VI m -> RL m m' -> Rel lp WP WG PG NG m0 SR JV m m'.
  Proof. intros m m' V (I & U). split; [ exact (iv_up _ I (vk _ _ U V)) | exact U ]. Qed.
  Lemma jx_w : forall m m', Mem.unchanged_on (R lp WG PG m0) m m' -> JX m -> JX m'.
  Proof. exact (jx_r lp pb pa N Hr Npa m0 (o_val _ _ _ _ HO) Vp). Qed.

  Lemma body : forall g f b fd, In (g, f) (BD ++ map (fun p => (fst p, fst (snd p))) CL) -> Genv.find_symbol ge g = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
  Proof. intros g f b fd I S F. destruct (Hbd _ _ I) as (b' & S' & F'). congruence. Qed.
  Lemma hand_ok : forall fid cs b fd m vs t m' v, In (fid, cs) HP -> Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    IV m -> VI m -> Forall2 (acl lp WG m0) cs vs -> eval_funcall function_entry2 ge m fd vs t m' v -> RL m m'.
  Proof.
    intros fid cs b fd m vs t m' v I S F HI HV A E.
    assert (Vg : forall g b, In g own -> Genv.find_symbol ge g = Some b -> Mem.valid_block m b) by (intros g b0 _ Sg; exact (Plt_Ple_trans _ _ _ (o_val _ _ _ _ HO _ _ Sg) (i_nb _ _ _ _ _ _ _ HI))).
    assert (V : Mem.valid_block m pb) by exact (Plt_Ple_trans _ _ _ Vp (i_nb _ _ _ _ _ _ _ HI)).
    assert (Np' : forall g, In g own -> Genv.find_symbol ge g <> Some pb) by (intros g Ig; apply Npa; apply in_or_app; left; exact Ig).
    assert (Hb : forall g f, In (g, f) BD -> exists b, Genv.find_symbol ge g = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f)) by (intros g f Ig; apply Hbd; apply in_or_app; left; exact Ig).
    assert (Hg : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b) by exact (o_val _ _ _ _ HO).
    destruct I as [ Q | [ Q | [ Q | [] ] ] ]; injection Q as <- <-.
    - rewrite (body _ print.f_print_text _ _ ltac:(apply in_or_app; right; apply (in_map (fun p => (fst p, fst (snd p))) CL (print._print_text, (print.f_print_text, [Any; Any; At STR]))); apply in_or_app; right; left; reflexivity) S F) in E.
      inv A. match goal with K : Forall2 _ _ _ |- _ => inv K end. match goal with K : Forall2 _ _ _ |- _ => inv K end. match goal with K : Forall2 _ [] _ |- _ => inv K end.
      destruct (text_ok lp Hcs Hcm Hcp Hb Hex pb pa N Hr Np' m Vg V _ _ _ _ _ _ ltac:(eassumption) (i_jx _ _ _ _ _ _ _ HI) E) as (J & U). exact (sr_rel lp pb pa N Npa m0 Hg _ _ _ _ HI J U).
    - rewrite (body _ print.f_print_text_fmt_int _ _ ltac:(apply in_or_app; right; apply (in_map (fun p => (fst p, fst (snd p))) CL (print._print_text_fmt_int, (print.f_print_text_fmt_int, [Any; Any; At STRF; Any]))); apply in_or_app; right; right; left; reflexivity) S F) in E.
      inv A. match goal with K : Forall2 _ _ _ |- _ => inv K end. match goal with K : Forall2 _ _ _ |- _ => inv K end. match goal with K : Forall2 _ _ _ |- _ => inv K end. match goal with K : Forall2 _ [] _ |- _ => inv K end.
      destruct (fmt_text_ok lp Hcs Hcm Hcp Hb Hex pb pa N Hr Np' m Vg V _ _ _ _ _ _ _ ltac:(eassumption) (i_jx _ _ _ _ _ _ _ HI) E) as (J & U). exact (sr_rel lp pb pa N Npa m0 Hg _ _ _ _ HI J U).
    - rewrite (body _ libultra_osViSwapBuffer.f_osViSwapBuffer _ _ ltac:(apply in_or_app; right; apply (in_map (fun p => (fst p, fst (snd p))) CL (game_init._osViSwapBuffer, (libultra_osViSwapBuffer.f_osViSwapBuffer, [Any]))); apply in_or_app; do 4 right; left; reflexivity) S F) in E.
      refine (swap_ok lp m0 SR JX Hg jx_w vi_sr _ _ _ _ _ _ HI HV E).
      intros fid cs b0 fd0 m1 vs0 t0 m2 v0 Ip. apply Hsp. do 4 right. destruct Ip as [ <- | [ <- | [] ] ]; [ left | right; left ]; reflexivity.
  Qed.

  (* a call of any function in CL from m0; by contract only SP *)
  Theorem draw_call : forall id f cs b fd vs t m' v, In (id, (f, cs)) CL -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    Forall2 (acl lp WG m0) cs vs -> IV m0 -> VI m0 -> eval_funcall function_entry2 ge m0 fd vs t m' v ->
    RL m0 m' /\ HoldRest.rest_cells lp bm m0 m' /\ (forall ch z, Mem.load ch m' bm z = Mem.load ch m0 bm z)
    /\ (PlatformKeep.plat_still lp m0 -> PlatformKeep.plat_still lp m') /\ VI m'.
  Proof.
    intros id f cs b fd vs t m' v I S F A HI HV E.
    assert (Hg : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b) by exact (o_val _ _ _ _ HO).
    assert (Hj : forall m m', Mem.unchanged_on (R lp WG PG m0) m m' -> JX m -> JX m') by exact (jx_r lp pb pa N Hr Npa m0 Hg Vp).
    assert (HT : forall i q, In (i, q) T -> exists bi, Genv.find_symbol ge i = Some bi /\ Genv.find_funct ge (Vptr bi Ptrofs.zero) = Some (Internal (r_f q))).
    { intros i q Iq. apply Hbd. apply in_or_app. right. apply (in_map (fun p => (fst p, fst (snd p))) CL (i, (r_f q, row_cl q))). apply in_or_app. left. exact (in_map (fun p => (fst p, (r_f (snd p), row_cl (snd p)))) T (i, q) Iq). }
    assert (HC : forall i r b fd m vs t m' v, In (i, r) T -> Genv.find_symbol ge i = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
      Forall2 (acl lp WG m0) (row_cl r) vs -> IV m -> VI m -> eval_funcall function_entry2 ge m fd vs t m' v -> RL m m').
    { intros i r b' fd' m vs' t' m1 v' I' S' F' A' HI' HV' E'.
      assert (W : forallb (fun g => mem_id g WG) WP = true /\ disj PG WG = true /\ disj NG WG = true /\ disj NG PG = true) by (vm_compute; auto). destruct W as (W1 & W2 & W3 & W4).
      assert (RV : Rel lp WP WG PG NG m0 SR JV m m1).
      { refine (proj1 (call_ok lp WP WG PG NG (HP ++ SP) T m0 SR JV Hg W1 W2 W3 W4 _ T_chk HT _ i r b' fd' m vs' t' m1 v' I' S' F' A' (iv_up _ HI' HV') E')).
        - intros x x' U (J1 & J2). split; [ exact (Hj _ _ U J1) | exact (vk _ _ (unch_RQ _ _ _ _ _ _ _ U) J2) ].
        - intros fid cs' bf fd1 x ws t1 x' w Is Sf Ff IVx Ax Ex. destruct (iv_dn _ IVx) as (I1 & V1). apply (rl_up _ _ V1).
          apply in_app_or in Is as [ Is | Is ]; [ exact (hand_ok _ _ _ _ _ _ _ _ _ Is Sf Ff I1 V1 Ax Ex) | exact (Hsp _ _ _ _ _ _ _ _ _ Is Sf Ff I1 Ax Ex) ]. }
      split; [ exact (proj1 (iv_dn _ (proj1 RV))) | exact (proj2 RV) ]. }
    assert (HR : RL m0 m').
    { apply in_app_or in I as [ I | I ].
      - apply in_map_iff in I as ((i, r) & Q & I). cbn [fst snd] in Q. injection Q as <- <- <-.
        exact (HC _ _ _ _ _ _ _ _ _ I S F A HI HV E).
      - assert (Ih : In (id, cs) HP \/ id = print._render_text_labels /\ f = print.f_render_text_labels /\ cs = []).
        { destruct I as [ Q | [ Q | [ Q | [ Q | [] ] ] ] ]; injection Q as <- <- <-; [ left; left; reflexivity | left; right; left; reflexivity | right; auto | left; do 2 right; left; reflexivity ]. }
        destruct Ih as [ Ih | (-> & -> & ->) ]; [ exact (hand_ok _ _ _ _ _ _ _ _ _ Ih S F HI HV A E) | ].
        rewrite (body _ print.f_render_text_labels _ _ ltac:(apply in_or_app; right; apply (in_map (fun p => (fst p, fst (snd p))) CL (print._render_text_labels, (print.f_render_text_labels, []))); apply in_or_app; right; right; right; left; reflexivity) S F) in E.
        inv A. refine (render_ok lp Hcs Hcm _ Hex pb pa N Hr Npa m0 Hg Vp HT _ _ _ _ _ HI E).
        + intros g f0 Ig. apply Hbd. apply in_or_app. left. exact Ig.
        + intros b0 fd0 m vs t0 m1 v0 S0 F0 I1 A0 E1. assert (W : forallb (fun g => mem_id g WG) WP = true /\ disj PG WG = true /\ disj NG WG = true /\ disj NG PG = true) by (vm_compute; auto). destruct W as (W1 & W2 & W3 & W4).
          refine (proj1 (call_ok lp WP WG PG NG SQ Tg m0 SR JX Hg W1 W2 W3 W4 Hj Tg_chk _ _ print._guOrtho (rp libultra_guOrthoF.f_guOrtho [libultra_guOrthoF._m] false []) b0 fd0 m vs t0 m1 v0 _ S0 F0 A0 I1 E1)).
          * intros i q Iq. apply HT. apply in_or_app. right. apply in_or_app. left. exact Iq.
          * intros fid cs' bf fd1 x ws t1 x' w Is. apply Hsp. apply in_or_app. right. exact Is.
          * do 4 right. left. reflexivity. }
    split; [ exact HR | split; [ exact (draw_rest_cells _ _ _ _ _ _ HO HR) | split; [ exact (bm_ld _ _ _ _ _ _ HO HR) | split; [ exact (draw_plat_still _ _ _ _ _ _ HO HR) | exact (vk _ _ (proj2 HR) HV) ] ] ] ].
  Qed.
End CALL.
