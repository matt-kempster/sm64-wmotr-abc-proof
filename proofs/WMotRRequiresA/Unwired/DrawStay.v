(* ======================================================================= *)
(* DrawStay.v (unwired, docs/drawing-plan.md step 7) -- what keeps DrawStart  *)
(* through the rest of the frame.                                            *)
(*   Oth m z n   the main pool's allocations that are no nodes                *)
(*   PbK         a run writes the main pool block only inside those: this is  *)
(*               all that is asked about the static nodes (stc_keep)          *)
(*   PtrK        the five pointers to those allocations stay (pla_keep)       *)
(*   stay        PbK, PtrK, the pool's three statics, the typed globals and   *)
(*               the slots: DrawStart holds after                            *)
(* PbK from the footprints the phases have:                                  *)
(*   mf_stay  MarioFoot.MFzb: Mario's turn, and the pointers and globals too;  *)
(*            mf_slt: the slots                                               *)
(*   pk_dyn   no dynamic block changes: PollKeep's KN, PreKeep.h_dyn           *)
(*   pk_cam   CamPhi.keep_RL: update_camera                                  *)
(*   pk_fx    LevelWalk.fx: the level code around the camera                  *)
(*   pk_hk    OtherKeep.Hk: one object's native                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require rendering_graph_node memory game_init mario_misc mario behavior_actions envfx_snow camera level_update object_list_processor surface_load area level_geo.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked.
From SM64.Proofs Require WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawScene DrawNode DrawStart DrawPlace.
From SM64.Proofs.WMotRRequiresA Require DrawHeap DrawEnvfx FfWorld ObjWorld RegRange MarioFoot CamPhi OtherKeep LinkWalk LidView LidHold CollSlots CamKeep RenderKeep AnimData LevelWalk LevelGvars CamPlay.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module MF := MarioFoot.
Module RR := RegRange.
Module HK := OtherKeep.

Definition PTRS : list (ident * Z) := [(camera._gCamera, 0); (surface_load._sSurfacePool, 0); (surface_load._sSurfaceNodePool, 0); (mario._gMarioAnimsBuf, 0); (mario._gMarioAnimsBuf, 8)].
Definition MPS : list ident := [ME._sPoolFreeSpace; ME._sPoolListHeadL; ME._sPoolListHeadR].
(* the globals' cells a frame does not write outside the drawing *)
Definition FIX : list (ident * Z * memory_chunk) := [(area._gObjParentGraphNode, 0, Mint16signed); (area._gObjParentGraphNode, 8, Mint32); (RGN._gCurGraphNodeObject, 0, Mint32);
  (RGN._gCurGraphNodeHeldObject, 0, Mint32); (RGN._gCurGraphNodeMasterList, 0, Mint32); (RGN._gShowDebugText, 0, Mint8signed); (envfx_snow._gEnvFxMode, 0, Mint8signed);
  (level_update._gMarioStates, 152, Mint32)].
(* MarioFoot.mf_ids has all of them but two, whose cells MFzb keeps beside it (mf_an, mf_bs) *)
Definition mf_has (g : ident) : bool := existsb (Pos.eqb g) MF.mf_ids.
Lemma mf_in : forall g, mf_has g = true -> In g MF.mf_ids.
Proof. intros g H. apply existsb_exists in H as (x & I & E). apply Pos.eqb_eq in E. subst x. exact I. Qed.
(* the same question for the other phases: the level code (LevelWalk.fx), update_camera (CamPhi.k_sym), an object's native (OtherKeep.hk_g) *)
Definition ALLG : list ident := nodup Pos.eq_dec (map fst PTRS ++ MPS ++ map (fun p => fst (fst p)) FIX).
Lemma mf_left : filter (fun g => negb (mf_has g)) ALLG = [mario._gMarioAnimsBuf; level_update._gMarioStates]. Proof. vm_compute. reflexivity. Qed.
Lemma lvl_left : filter (fun g => existsb (Pos.eqb g) LevelGvars.level_gvars) ALLG = []. Proof. vm_compute. reflexivity. Qed.
Lemma cam_left : filter (fun g => negb (CamPlay.off_fp g)) ALLG = [camera._gCamera]. Proof. vm_compute. reflexivity. Qed.
Lemma obj_left : filter (fun g => negb (HK.g_ok Mint32 g 0)) ALLG = [area._gObjParentGraphNode]. Proof. vm_compute. reflexivity. Qed.

Section STAY.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variables (bm bF bL bR bc pb bp bo : block) (lo hi : Z).
  Variable ND : block -> ptrofs -> Prop.
  Variable TY : block -> ptrofs -> Z.
  Notation u := Ptrofs.unsigned.
  Notation sym g b := (Genv.find_symbol ge g = Some b).
  Notation slp k := (Ptrofs.repr (k * 608)).
  Notation Al_ := (Al lp pb ND TY).
  Notation Pla_ := (Pla lp pb lo hi ND TY).
  Notation Stc_ := (Stc lp pb bp bo ND TY).
  Hypothesis HY : Lay lp bm bF bL bR bc pb bp bo lo hi ND TY.

  Definition Oth (m : mem) (z n : Z) : Prop := Al_ m pb z n /\ existsb (Z.eqb n) (map ext TYS) = false.
  Definition PbK (m m' : mem) : Prop := forall ch z v, (forall z' n, Oth m z' n -> z + size_chunk ch <= z' \/ z' + n <= z) ->
    Mem.load ch m pb z = Some v -> Mem.load ch m' pb z = Some v.
  Definition PtrK (m m' : mem) : Prop := forall g d b, In (g, d) PTRS -> sym g b -> Mem.load Mint32 m' b d = Mem.load Mint32 m b d.
  (* the static nodes' bytes are there *)
  Definition Rd (m : mem) : Prop := forall o, ND pb o -> Mem.range_perm m pb (u o) (u o + ext (TY pb o)) Cur Readable.

  Lemma al_keep : forall m m' b z n, PtrK m m' -> Al_ m' b z n -> Al_ m b z n.
  Proof.
    intros m m' b z n K H. destruct H as [ b o N E | bg b o S L | id n bg b o I S L | d n bg b o I S L | bg b o S L ].
    - apply al_node; assumption.
    - eapply al_cam; [ exact S | ]. rewrite <- (K _ 0 _ ltac:(cbn; tauto) S). exact L.
    - eapply al_pool; [ exact I | exact S | ]. rewrite <- L. symmetry. refine (K id 0 _ _ S). cbn [FfWorld.cam_pools In] in I. destruct I as [ E | [ E | [] ] ]; injection E as <- <-; cbn; tauto.
    - eapply al_anim; [ exact I | exact S | ]. rewrite <- L. symmetry. refine (K mario._gMarioAnimsBuf d _ _ S). cbn [FfWorld.ab_ptrs In] in I. destruct I as [ E | [ E | [] ] ]; injection E as <- <-; cbn; tauto.
    - eapply al_si; [ exact S | ]. rewrite <- (K surface_load._sSurfaceNodePool 0 _ ltac:(cbn; tauto) S). exact L.
  Qed.
  Lemma pk_trans : forall m1 m2 m3, PtrK m1 m2 -> PbK m1 m2 -> PbK m2 m3 -> PbK m1 m3.
  Proof. intros m1 m2 m3 K A B ch z v H L. apply B; [ intros z' n (X & E); exact (H _ _ (conj (al_keep _ _ _ _ _ K X) E)) | exact (A _ _ _ H L) ]. Qed.
  Lemma ptr_trans : forall m1 m2 m3, PtrK m1 m2 -> PtrK m2 m3 -> PtrK m1 m3.
  Proof. intros m1 m2 m3 A B g d b I S. rewrite (B _ _ _ I S). exact (A _ _ _ I S). Qed.
  Theorem pla_keep : forall m m', Ple (Mem.nextblock m) (Mem.nextblock m') -> PtrK m m' -> Pla_ m -> Pla_ m'.
  Proof.
    intros m m' Nb K [ P1 P2 P3 P4 P5 ]. assert (V : forall b, Mem.valid_block m b -> Mem.valid_block m' b) by (intros b X; exact (Plt_Ple_trans _ _ _ X Nb)). constructor.
    - intros z n H. exact (P1 _ _ (al_keep _ _ _ _ _ K H)).
    - intros o N z n H. exact (P2 _ N _ _ (al_keep _ _ _ _ _ K H)).
    - intros b z n H. destruct (P3 _ _ _ (al_keep _ _ _ _ _ K H)) as (A & B). auto.
    - auto.
    - intros g b S. exact (V _ (P5 _ _ S)).
  Qed.

  Section ONE.
  Variables m m' : mem.
  Hypothesis HP : Pla_ m.
  Hypothesis HK : PbK m m'.
  Lemma node_off : forall o d n, ND pb o -> 0 <= d -> d + n <= ext (TY pb o) -> forall z' n', Oth m z' n' -> u o + d + n <= z' \/ z' + n' <= u o + d.
  Proof.
    intros o d n N D F z' n' (A & E). destruct (p_ap _ _ _ _ _ _ _ HP _ N _ _ A) as [ (_ & ->) | [ X | X ] ]; [ | right; lia | left; lia ].
    enough (Y : existsb (Z.eqb (ext (TY pb o))) (map ext TYS) = true) by congruence. apply existsb_exists. eexists. split; [ exact (in_map ext _ _ (ty_in _ _ _ _ _ _ _ _ _ _ _ _ _ HY _ _ N)) | apply Z.eqb_refl ].
  Qed.
  Lemma st_ld : Rd m -> forall o d ch v, ND pb o -> 0 <= d -> d + size_chunk ch <= ext (TY pb o) -> Mem.load ch m' pb (u o + d) = Some v -> Mem.load ch m pb (u o + d) = Some v.
  Proof.
    intros R o d ch v N D F L. assert (X : exists w, Mem.load ch m pb (u o + d) = Some w).
    { apply Mem.valid_access_load. split; [ intros i Hi; apply (R _ N); lia | exact (proj2 (Mem.load_valid_access _ _ _ _ _ L)) ]. }
    destruct X as (w & X). rewrite (HK _ _ _ (node_off _ _ _ N D F) X) in L. congruence.
  Qed.
  Lemma rd_keep : Rd m -> Rd m'.
  Proof.
    intros R o N i Hi. assert (X : exists w, Mem.load Mint8unsigned m pb (u o + (i - u o)) = Some w).
    { apply Mem.valid_access_load. split; [ intros j Hj; cbn [size_chunk] in Hj; apply (R _ N); lia | apply Z.divide_1_l ]. }
    destruct X as (w & X). apply HK in X; [ | apply node_off; [ exact N | lia | cbn [size_chunk]; lia ] ].
    apply (proj1 (Mem.load_valid_access _ _ _ _ _ X)). cbn [size_chunk]. lia.
  Qed.

  (* the static nodes: their bytes are all that Stc reads *)
  Theorem stc_keep : Rd m -> Stc_ m -> Stc_ m'.
  Proof.
    intros R HC. assert (E20 : forall o, ND pb o -> 20 <= ext (TY pb o)) by (intros o N; exact (ext20 _ _ _ _ _ _ _ _ _ _ _ _ _ HY _ _ N)).
    assert (EF : forall o, ND pb o -> In (TY pb o) LT -> 24 <= ext (TY pb o)) by (intros o N I; exact (lt24 _ I)).
    assert (FL : forall z, In z FT -> In z LT) by (intros z I; right; right; exact I).
    assert (GF : forall z id, In (z, id) G_CB -> In z LT).
    { assert (A : forallb (fun p => zm (fst p) LT) G_CB = true) by (vm_compute; reflexivity). rewrite forallb_forall in A. intros z id I. exact (in_zm _ _ (A _ I)). }
    pose proof (st_ld R) as LD. constructor.
    - intros o N. destruct (c_tag _ _ _ _ _ _ _ HC _ N) as (i & L & E). exists i. split; [ | exact E ]. pose proof (E20 _ N). rewrite <- (Z.add_0_r (u o)) in L |- *.
      apply HK; [ apply node_off; [ exact N | lia | cbn [size_chunk]; lia ] | exact L ].
    - intros o d v N D L. pose proof (E20 _ N). apply LD in L; [ | exact N | lia | cbn [size_chunk]; lia ]. exact (c_link _ _ _ _ _ _ _ HC _ _ _ N D L).
    - intros o v N T L. apply LD in L; [ | exact N | lia | rewrite T; vm_compute; discriminate ]. exact (c_shc _ _ _ _ _ _ _ HC _ _ N T L).
    - intros o v N I L. pose proof (EF _ N (FL _ I)). apply LD in L; [ | exact N | lia | cbn [size_chunk]; lia ]. exact (c_fn _ _ _ _ _ _ _ HC _ _ N I L).
    - intros o i N I L. pose proof (E20 _ N). apply LD in L; [ | exact N | lia | cbn [size_chunk]; lia ]. exact (c_lay _ _ _ _ _ _ _ HC _ _ N I L).
    - intros o v N T L. apply LD in L; [ | exact N | lia | rewrite T; vm_compute; discriminate ]. exact (c_objn _ _ _ _ _ _ _ HC _ _ N T L).
    - intros o v N T L. apply LD in L; [ | exact N | lia | rewrite T; vm_compute; discriminate ]. exact (c_par _ _ _ _ _ _ _ HC _ _ N T L).
    - intros o b N T S L. apply LD in L; [ | exact N | lia | rewrite T; vm_compute; discriminate ]. destruct (c_env _ _ _ _ _ _ _ HC _ _ N T S L) as (w & Lw & Z0). exists w. split; [ | exact Z0 ].
      apply HK; [ apply node_off; [ exact N | lia | rewrite T; vm_compute; discriminate ] | exact Lw ].
    - intros o o' b N N' T T' S L L'. apply LD in L; [ | exact N | lia | rewrite T; vm_compute; discriminate ]. apply LD in L'; [ | exact N' | lia | rewrite T'; vm_compute; discriminate ].
      exact (c_one _ _ _ _ _ _ _ HC _ _ _ N N' T T' S L L').
    - intros c o b d n o' N Ic I S L Iw D L8 N'. pose proof (E20 _ N). pose proof (EF _ N (GF _ _ I)). apply LD in L; [ | exact N | lia | cbn [size_chunk]; lia ]. apply LD in L8; [ | exact N | lia | cbn [size_chunk]; lia ].
      exact (c_sib _ _ _ _ _ _ _ HC _ _ _ _ _ _ N Ic I S L Iw D L8 N').
  Qed.
  End ONE.

  (* ---- PbK from the phases' footprints ---- *)
  Lemma pk_dyn : forall m m', Ple (Genv.genv_next ge) pb -> (forall b, Ple (Genv.genv_next ge) b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) -> PbK m m'.
  Proof. intros m m' N K ch z v _ L. rewrite (K _ N). exact L. Qed.
  Lemma pk_cam : forall m m' cb co bg, RenderKeep.phiw lp bm m -> CamKeep.cam_ran lp m m' cb co -> sym camera._gCamera bg -> Mem.load Mint32 m bg 0 = Some (Vptr cb co) -> PbK m m'.
  Proof.
    intros m m' cb co bg Ph Ran S Lg ch z v H L. pose proof (CamPhi.keep_RL lp m m' cb co Ran) as KR. rewrite KR; [ exact L | | ].
    - exact (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ (Mem.load_valid_access _ _ _ _ _ L) (perm_any_N _))).
    - apply CamPhi.roff_RL. split.
      + intros X. destruct (CamPhi.fpl_inv lp _ X) as (x & _ & Sx). exact (y_pb _ _ _ _ _ _ _ _ _ _ _ _ _ HY _ Sx).
      + destruct (eq_block pb cb) as [ E | E ]; [ right | left; exact E ]. subst cb. pose proof (al_cam lp pb ND TY m _ _ _ S Lg) as A. destruct (H _ _ (conj A eq_refl)) as [ X | X ]; [ right | left ]; exact X.
  Qed.
  (* the level code: HUD counters, paintings, the warp tail (LevelWalk.lv_stmt) *)
  Lemma pk_fx : forall Xs m m', LevelWalk.fx lp bm Xs m m' -> PbK m m'.
  Proof.
    intros Xs m m' F ch z v _ L. pose proof (y_pb _ _ _ _ _ _ _ _ _ _ _ _ _ HY) as Np. rewrite (LevelWalk.fx_load _ _ _ _ _ _ _ _ F); [ exact L | ].
    intros i _ [ (g & _ & S) | (E & _) ]; [ exact (Np _ S) | ]. pose proof (y_bm _ _ _ _ _ _ _ _ _ _ _ _ _ HY) as Sm. rewrite <- E in Sm. exact (Np _ Sm).
  Qed.
  (* an object's native: the surface loader's ranges and the respawn bits *)
  Lemma pk_hk : forall m m' pool la no so rs k0 bg bn bs o, HK.Hk lp pool la pb no so rs k0 m m' ->
    sym camera._gCamera bg -> Mem.load Mint32 m bg 0 = Some (Vptr pb o) ->
    sym surface_load._sSurfaceNodePool bn -> Mem.load Mint32 m bn 0 = Some (Vptr pb no) -> sym surface_load._sSurfacePool bs -> Mem.load Mint32 m bs 0 = Some (Vptr pb so) -> PbK m m'.
  Proof.
    intros m m' pool la no so rs k0 bg bn bs o K Sg Lg Sn Ln Ss Ls ch z v H L. pose proof (y_pb _ _ _ _ _ _ _ _ _ _ _ _ _ HY) as Np.
    refine (HK.hk_g _ _ _ _ _ _ _ _ _ _ K ch pb z v _ _ _ _ L).
    - intros (g & _ & S). exact (Np _ S).
    - intros i Hi. split.
      + intros (_ & Q). pose proof (al_si lp pb ND TY m _ _ _ Sn Ln) as A1. pose proof (al_pool lp pb ND TY m surface_load._sSurfaceNodePool 56000 _ _ _ ltac:(cbn; tauto) Sn Ln) as A2.
        pose proof (al_pool lp pb ND TY m surface_load._sSurfacePool 110400 _ _ _ ltac:(cbn; tauto) Ss Ls) as A3.
        pose proof (H _ _ (conj A1 eq_refl)) as B1. pose proof (H _ _ (conj A2 eq_refl)) as B2. pose proof (H _ _ (conj A3 eq_refl)) as B3.
        change FfWorld.SI_SPAN with 320 in B1. change ObjWorld.SI_SPAN with 320 in Q; change FfWorld.SI_SPAN with 320 in Q. lia.
      + intros [ (g & a & b & _ & S & _) | (g & _ & S) ]; exact (Np _ S).
    - intros S. destruct (Np _ S).
    - right. intros _. exists o. unfold LidHold.gl. rewrite Sg. rewrite ObjWorld.CM.load_eq. exact Lg.
  Qed.

  (* ---- the slots, from obj_w's clauses and SG (branch premise-words) ---- *)
  Lemma slt_of : forall m, ObjWorld.node24 bp m -> ObjWorld.gfx_ok ge bp m ->
    (forall k, 0 <= k < 240 -> Mem.load Mint32 m bp (k * 608 + 16) = Some (Vint Int.zero)) ->
    (forall k v, 0 <= k < 240 -> Mem.load Mint32 m bp (k * 608 + 20) = Some v -> stat_or0 pb ND v) ->
    (forall bG v, sym behavior_actions._gMarioObject bG -> Mem.load Mint32 m bG 0 = Some v -> forall b o, v = Vptr b o -> slot_or0 bp v) ->
    (forall bG k v, sym behavior_actions._gMarioObject bG -> 0 <= k < 240 -> Mem.load Mint32 m bG 0 = Some (Vptr bp (slp k)) -> Mem.load Mint32 m bp (k * 608 + 108) = Some v -> v = Vint Int.zero) ->
    Slt lp pb bp ND m /\ forall v, Mem.load Mint32 m bo 16 = Some v -> slot_or0 bp v.
  Proof.
    intros m N24 GX CH SH MO PV. destruct (GX _ (y_bo _ _ _ _ _ _ _ _ _ _ _ _ _ HY)) as (GX1 & GX2). split.
    - constructor; try assumption.
      + intros k v K L. destruct (GX1 k K) as (_ & _ & j & J & E). change (Mem.load Mint32 m bp (k * 608 + 8) = Some (ObjWorld.slot_v bp j)) in E. rewrite E in L. injection L as <-. right. exists j. split; [ exact J | reflexivity ].
      + intros k v K L. rewrite (CH _ K) in L. congruence.
    - intros v L. destruct GX2 as [ E | (j & J & E) ]; change ObjWorld.G_CHILD with 16 in E; rewrite E in L; injection L as <-; [ left; reflexivity | right; exists j; split; [ exact J | reflexivity ] ].
  Qed.

  (* one phase, or several: nothing else of the phase is asked *)
  Theorem stay : forall m m', Pla_ m -> Val lp bm bF bL bR bc pb bp bo lo hi ND TY m -> Rd m ->
    Ple (Mem.nextblock m) (Mem.nextblock m') -> PtrK m m' -> PbK m m' ->
    (forall g b, In g MPS -> sym g b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0) ->
    (forall g d ch b, In (g, d, ch) FIX -> sym g b -> Mem.load ch m' b d = Mem.load ch m b d) ->
    (* written by the phase: the cursors, the object list's head, heldObj, the slots *)
    (forall g b, In g G_PG -> sym g b -> exists v, Mem.load Mint32 m' b 0 = Some v /\ SPv lp G_WP v) ->
    (forall v, Mem.load Mint32 m' bo 16 = Some v -> slot_or0 bp v) ->
    (forall v, Mem.load Mint32 m' bm 124 = Some v -> slot_or0 bp v) ->
    Slt lp pb bp ND m' ->
    Pla_ m' /\ Val lp bm bF bL bR bc pb bp bo lo hi ND TY m' /\ Rd m' /\ DrawStart lp bm bF bL bR bc pb lo hi (SRp lp bc pb lo hi ND TY) ND m'.
  Proof.
    intros m m' HP HV R Nb K P Mp Fx Cu Chd Hld Sl. pose proof (pla_keep _ _ Nb K HP) as HP'.
    assert (HV' : Val lp bm bF bL bR bc pb bp bo lo hi ND TY m').
    { constructor; [ exact Sl | exact (stc_keep _ _ HP P R (v_stc _ _ _ _ _ _ _ _ _ _ _ _ _ _ HV)) | | ].
      - destruct (v_glo _ _ _ _ _ _ _ _ _ _ _ _ _ _ HV) as [ G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 ].
        pose proof (y_bo _ _ _ _ _ _ _ _ _ _ _ _ _ HY) as So. pose proof (y_bc _ _ _ _ _ _ _ _ _ _ _ _ _ HY) as Sc. pose proof (y_bm _ _ _ _ _ _ _ _ _ _ _ _ _ HY) as Sm. constructor; try assumption.
        + rewrite (Fx _ 0 Mint16signed _ ltac:(cbn; tauto) So). exact G1.
        + intros v L. rewrite (Fx _ 8 Mint32 _ ltac:(cbn; tauto) So) in L. exact (G2 _ L).
        + intros b v S L. rewrite (Fx RGN._gCurGraphNodeObject 0 Mint32 _ ltac:(cbn; tauto) S) in L. exact (G4 _ _ S L).
        + intros b v S L. rewrite (Fx RGN._gCurGraphNodeHeldObject 0 Mint32 _ ltac:(cbn; tauto) S) in L. exact (G5 _ _ S L).
        + rewrite (Fx RGN._gCurGraphNodeMasterList 0 Mint32 _ ltac:(cbn; tauto) Sc). exact G6.
        + intros b S. rewrite (Fx RGN._gShowDebugText 0 Mint8signed _ ltac:(cbn; tauto) S). exact (G8 _ S).
        + intros b v S L. rewrite (Fx envfx_snow._gEnvFxMode 0 Mint8signed _ ltac:(cbn; tauto) S) in L. exact (G9 _ _ S L).
        + intros b o L. rewrite (Fx _ 152 Mint32 _ ltac:(cbn; tauto) Sm) in L. exact (G10 _ _ L).
      - destruct (v_mp _ _ _ _ _ _ _ _ _ _ _ _ _ _ HV) as (A & B & C).
        split; [ rewrite (Mp ME._sPoolFreeSpace _ ltac:(cbn; tauto) (y_bF _ _ _ _ _ _ _ _ _ _ _ _ _ HY)); exact A | split; [ rewrite (Mp ME._sPoolListHeadL _ ltac:(cbn; tauto) (y_bL _ _ _ _ _ _ _ _ _ _ _ _ _ HY)); exact B
          | rewrite (Mp ME._sPoolListHeadR _ ltac:(cbn; tauto) (y_bR _ _ _ _ _ _ _ _ _ _ _ _ _ HY)); exact C ] ]. }
    split; [ exact HP' | split; [ exact HV' | split; [ exact (rd_keep _ _ HP P R) | ] ] ]. exact (place_start _ _ _ _ _ _ _ _ _ _ _ _ _ HY _ HP' HV').
  Qed.
  (* Mario's turn: everything `stay' asks but the slots *)
  Theorem mf_stay : forall (tk mk : Prop) m m' bg cb co, MF.MFzb (tk := tk) (mk := mk) ge bm m m' -> Ple (Genv.genv_next ge) pb ->
    sym camera._gCamera bg -> Mem.load Mint32 m bg 0 = Some (Vptr cb co) ->
    PbK m m' /\ PtrK m m' /\ (forall g b, In g MPS -> sym g b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0) /\
    (forall g d ch b, In (g, d, ch) FIX -> sym g b -> Mem.load ch m' b d = Mem.load ch m b d).
  Proof.
    intros tk mk m m' bg cb co K N Sg Lg.
    assert (GL : forall g b ch z, mf_has g = true -> sym g b -> Mem.load ch m' b z = Mem.load ch m b z) by (intros g b ch z H S; exact (MF.mf_gl _ _ _ _ K g b ch z (mf_in g H) S)).
    split; [ | split; [ | split ] ].
    - intros ch z v H L. rewrite <- L. apply (MF.mf_dynk _ _ _ _ K); [ | exact N | split ].
      + exact (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ (Mem.load_valid_access _ _ _ _ _ L) (perm_any_N _))).
      + intros ab bt ot S La. destruct (eq_block pb bt) as [ <- | X ]; [ right | left; exact X ].
        destruct (H _ _ (conj (al_anim lp pb ND TY m 8 AnimData.BUFSZ _ _ _ ltac:(cbn; tauto) S La) eq_refl)); [ left | right ]; assumption.
      + exists bg, cb, co. split; [ exact Sg | split; [ exact Lg | ] ]. destruct (eq_block pb cb) as [ <- | X ]; [ right | left; exact X ].
        destruct (H _ _ (conj (al_cam lp pb ND TY m _ _ _ Sg Lg) eq_refl)); [ left | right ]; assumption.
    - intros g d b I S. unfold PTRS in I. cbn [In] in I.
      destruct I as [ E | [ E | [ E | [ E | [ E | [] ] ] ] ] ]; injection E as <- <-; try (refine (GL _ b Mint32 0 _ S); vm_compute; reflexivity); destruct (MF.mf_an _ _ _ _ K b S); assumption.
    - intros g b I S. apply (GL g); [ | exact S ]. unfold MPS in I. cbn [In] in I. destruct I as [ <- | [ <- | [ <- | [] ] ] ]; vm_compute; reflexivity.
    - intros g d ch b I S. unfold FIX in I. cbn [In] in I.
      repeat (destruct I as [ E | I ]; [ injection E as <- <- <-; first [ refine (GL _ b _ _ _ S); vm_compute; reflexivity
        | pose proof (y_bm _ _ _ _ _ _ _ _ _ _ _ _ _ HY) as Sm; rewrite S in Sm; injection Sm as ->; exact (MF.mf_bs _ _ _ _ K) ] | ]). destruct I.
  Qed.
  (* ... and the slots *)
  Lemma mf_slt : forall (tk mk : Prop) m m' k0, MF.MFzb (tk := tk) (mk := mk) ge bm m m' -> CollSlots.used_slot bm m -> 0 <= k0 < 240 -> Mem.load Mint32 m bm WMotRWorld.MARIOOBJ_OFF = Some (Vptr bp (slp k0)) ->
    Slt lp pb bp ND m ->
    Slt lp pb bp ND m' /\ (Glo lp bm bc pb bp bo ND TY m -> forall v, Mem.load Mint32 m' bo 16 = Some v -> slot_or0 bp v).
  Proof.
    intros tk mk m m' k0 K US K0 L0 [ S1 S2 S3 S4 S5 S6 ]. pose proof (y_bo _ _ _ _ _ _ _ _ _ _ _ _ _ HY) as So.
    assert (U0 : u (slp k0) = k0 * 608) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
    assert (W : forall k d ch, 0 <= k < 240 -> In (d, ch) [(0, Mint16signed); (8, Mint32); (16, Mint32); (20, Mint32); (108, Mint32)] -> Mem.load ch m' bp (k * 608 + d) = Mem.load ch m bp (k * 608 + d)).
    { intros k d ch Kk I. destruct (Z.eq_dec k k0) as [ -> | N ].
      - cbn [In] in I. destruct I as [ E | [ E | [ E | [ E | [ E | [] ] ] ] ] ]; injection E as <- <-; pose proof (MF.mf_his _ _ _ _ K bp (slp k0)) as H; rewrite U0 in H; (apply H; [ exact L0 | cbn; tauto ]).
      - apply (MF.mf_all _ _ _ _ K US bp (slp k0) k d ch L0 Kk).
        + unfold MF.apart_mo. rewrite U0. lia.
        + unfold MF.offist. change MF.MF_IST with 308. cbn [In] in I. destruct I as [ E | [ E | [ E | [ E | [ E | [] ] ] ] ] ]; injection E as <- <-; cbn [size_chunk]; lia. }
    assert (MO : forall bG, sym behavior_actions._gMarioObject bG -> Mem.load Mint32 m' bG 0 = Mem.load Mint32 m bG 0).
    { intros bG S. refine (MF.mf_gl _ _ _ _ K object_list_processor._gMarioObject bG Mint32 0 _ S). exact (mf_in object_list_processor._gMarioObject ltac:(vm_compute; reflexivity)). }
    split.
    - constructor.
      + intros k Kk. pose proof (W k 0 Mint16signed Kk ltac:(cbn; tauto)) as E. rewrite Z.add_0_r in E. rewrite E. exact (S1 _ Kk).
      + intros k v Kk L. rewrite (W k 8 Mint32 Kk ltac:(cbn; tauto)) in L. exact (S2 _ _ Kk L).
      + intros k v Kk L. rewrite (W k 16 Mint32 Kk ltac:(cbn; tauto)) in L. exact (S3 _ _ Kk L).
      + intros k v Kk L. rewrite (W k 20 Mint32 Kk ltac:(cbn; tauto)) in L. exact (S4 _ _ Kk L).
      + intros bG v S L. rewrite (MO _ S) in L. exact (S5 _ _ S L).
      + intros bG k v S Kk L Lv. rewrite (MO _ S) in L. rewrite (W k 108 Mint32 Kk ltac:(cbn; tauto)) in Lv. exact (S6 _ _ _ S Kk L Lv).
    - intros G v L. assert (E : Mem.load Mint32 m' bo 16 = Mem.load Mint32 m bo 16) by (refine (MF.mf_gl _ _ _ _ K area._gObjParentGraphNode bo Mint32 16 _ So); exact (mf_in area._gObjParentGraphNode ltac:(vm_compute; reflexivity))). rewrite E in L. exact (g_pchd _ _ _ _ _ _ _ _ _ G _ L).
  Qed.
End STAY.
