(* ======================================================================= *)
(* LidUnl.v -- the end-of-frame unload keeps what LidFloor.mplat_lid reads.  *)
(*   CF / FK    the cells: the partition heads, gMarioObject, the node pool's *)
(*              pointer cell, block P from the node pool on (every node and   *)
(*              surface), every object slot from +136 on (position and raw    *)
(*              data).  FK m0 m: they read the same in m as in m0             *)
(*   FK_fl      so fl_same (LidFloor)                                        *)
(*   unl_FK     a real unload_deactivated_objects keeps them (UnloadKeep,     *)
(*              UnloadLoop, UnloadSharp): from ClearKeep.Pc, no new premise   *)
(*   mplat_unl  update_mario_platform after that call never names a freed     *)
(*              cannon lid's slot: H is asked before the unload only          *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load surface_collision object_list_processor level_update mario
  platform_displacement area spawn_object wmotr_level_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld RenderKeep FloorList FloorHeight RegRange.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc PollKeep PlatformKeep ObjPhase ObjLoop
  ClearKeep UnloadObj UnloadLoop UnloadKeep UnloadSharp UnloadRows UnloadSi UnloadPc BlindKeep AudioInv CapAudio LsContract.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat LidFloor.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module SO := spawn_object.

(* 2026-12-26: and the globals H's view reads, and the camera's cutscene byte *)
Definition vw_ids : list ident := [save_file._gCurrSaveFileNum; save_file._gCurrCourseNum; save_file._gSaveBuffer; camera._gCamera; camera._gCameraMovementFlags;
  camera._gCutsceneTimer; camera._sCutsceneShot; camera._sObjectCutscene; camera._gRecentCutscene; platform_displacement._gMarioPlatform; level_update._gMarioStates;
  surface_load._sSurfacePool].
Definition fk_ids : list ident := OLP._gMarioObject :: surface_load._sSurfaceNodePool :: part_ids ++ vw_ids.

(* ---- 1. the cells ---- *)
Section CELLS.
  Variable ge : genv.
  Variable pool : block.

  Definition CF (m : mem) (b : block) (z n : Z) : Prop :=
    (exists id, In id fk_ids /\ Genv.find_symbol ge id = Some b)
    \/ (exists no, OW.gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr b no) m /\ u no <= z /\ Mem.valid_block m b)
    \/ (b = pool /\ exists k, 0 <= k < OW.NSLOT /\ k * OW.OSZ + 136 <= z /\ z + n <= (k + 1) * OW.OSZ)
    \/ (exists co, OW.gcell ge camera._gCamera Mint32 (Vptr b co) m /\ Ple (Genv.genv_next ge) b /\ z = u co + 48 /\ n = 1 /\ Mem.valid_block m b).

  Definition FK (m0 m : mem) : Prop :=
    Ple (Mem.nextblock m0) (Mem.nextblock m)
    /\ forall ch b z, CF m0 b z (size_chunk ch) -> Mem.load ch m b z = Mem.load ch m0 b z.

  Lemma np_id : In surface_load._sSurfaceNodePool fk_ids.
  Proof. right. left. reflexivity. Qed.

  Lemma CF_mv : forall m0 m b z n, FK m0 m -> CF m0 b z n -> CF m b z n.
  Proof.
    intros m0 m b z n (N & L) [H | [(no & (bc & Hs & Lc) & Hz & V) | [H | (co & (bc & Hs & Lc) & Gd & Hz & Hn & V)]]]; [ left; exact H | right; left | right; right; left; exact H | right; right; right ].
    2: { exists co. split; [ exists bc; split; [ exact Hs | ] | split; [ exact Gd | split; [ exact Hz | split; [ exact Hn | exact (Plt_Ple_trans _ _ _ V N) ] ] ] ].
         rewrite L; [ exact Lc | left; exists camera._gCamera; split; [ apply ObjPhase.existsb_in; vm_compute; reflexivity | exact Hs ] ]. }
    exists no. split; [ exists bc; split; [ exact Hs | ] | split; [ exact Hz | exact (Plt_Ple_trans _ _ _ V N) ] ].
    rewrite L; [ exact Lc | left; exists surface_load._sSurfaceNodePool; exact (conj np_id Hs) ].
  Qed.
  Lemma FK_refl : forall m, FK m m.
  Proof. intros m. split; [ apply Ple_refl | reflexivity ]. Qed.
  Lemma FK_trans : forall m0 m1 m2, FK m0 m1 -> FK m1 m2 -> FK m0 m2.
  Proof.
    intros m0 m1 m2 H (N2 & L2). pose proof H as (N1 & L1). split; [ exact (Ple_trans _ _ _ N1 N2) | ].
    intros ch b z C. rewrite (L2 ch b z (CF_mv _ _ _ _ _ H C)). exact (L1 ch b z C).
  Qed.

  (* a change off the cells *)
  Lemma FK_unch : forall (Q : block -> Z -> Prop) m m2, Ple (Genv.genv_next ge) (Mem.nextblock m) ->
    Genv.find_symbol ge OLP._gObjectPool = Some pool ->
    Mem.unchanged_on Q m m2 -> (forall b z n i, CF m b z n -> z <= i < z + n -> Q b i) -> FK m m2.
  Proof.
    intros Q m m2 G Hp U H. split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ].
    intros ch b z C. apply (Mem.load_unchanged_on_1 Q m m2 ch b z U).
    - destruct C as [(id & _ & Hs) | [(no & _ & _ & V) | [(-> & _) | (co & _ & _ & _ & _ & V)]]]; [ | exact V | | exact V ].
      + exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) G).
      + exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) G).
    - intros i Hi. exact (H b z _ i C Hi).
  Qed.
  Lemma FK_store : forall ch m bt zt v m2, Mem.store ch m bt zt v = Some m2 ->
    (forall b z n, CF m b z n -> b <> bt \/ z + n <= zt \/ zt + size_chunk ch <= z) -> FK m m2.
  Proof.
    intros ch m bt zt v m2 St H. split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ St); apply Ple_refl | ].
    intros ch' b z C. exact (Mem.load_store_other _ _ _ _ _ _ St _ _ _ (H b z _ C)).
  Qed.

  (* a global that is none of them *)
  Lemma CF_ne : forall bm m id bt b z n, OW.obj_w ge bm m -> Genv.find_symbol ge OLP._gObjectPool = Some pool ->
    Genv.find_symbol ge id = Some bt -> existsb (Pos.eqb id) (OLP._gObjectPool :: fk_ids) = false ->
    CF m b z n -> b <> bt.
  Proof.
    intros bm m id bt b z n How Hp Hs Ne C ->.
    assert (Nid : forall id', In id' (OLP._gObjectPool :: fk_ids) -> Genv.find_symbol ge id' = Some bt -> False).
    { intros id' Hi Hs'. assert (E : id = id') by (eapply Genv.genv_vars_inj; eassumption). subst id'.
      assert (T : existsb (Pos.eqb id) (OLP._gObjectPool :: fk_ids) = true)
        by (apply existsb_exists; exists id; split; [ exact Hi | apply Pos.eqb_refl ]).
      rewrite T in Ne. discriminate Ne. }
    destruct C as [(id' & Hi & Hs') | [(no & Gc & _) | [(-> & _) | (co & _ & Gd & _)]]].
    - exact (Nid id' (or_intror Hi) Hs').
    - pose proof How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & C0).
      destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ C0) as (P & no2 & so2 & HPn & _ & (b2 & Hs2 & L2) & _).
      destruct Gc as (b1 & Hs1 & L1). rewrite Hs2 in Hs1. injection Hs1 as <-. rewrite L2 in L1. injection L1 as -> _.
      pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Plt, Ple in *. lia.
    - exact (Nid _ (or_introl eq_refl) Hp).
    - pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Plt, Ple in *. lia.
  Qed.

  (* ---- 2. fl_same ---- *)
  Lemma ol_back : forall m0 m P no, FK m0 m ->
    OW.gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m0 ->
    forall hd s, on_list m hd s -> forall f l, OW.swalk P no m0 f hd = Some l -> on_list m0 hd s.
  Proof.
    intros m0 m P no (_ & L) Gc hd s O.
    induction O as [bn on s Hl | bn on nx s Hl O IH]; intros f l Hw;
      (destruct f as [| f]; [ discriminate Hw | ]); cbn [OW.swalk] in Hw;
      (destruct (Pos.eqb bn P && OW.in_np no (u on)) eqn:E; [ | discriminate Hw ]);
      apply andb_prop in E as [E N]; apply Pos.eqb_eq in E; subst bn; rewrite !OW.CM.load_eq in Hw;
      destruct (Mem.load Mint32 m0 P (u (Ptrofs.add on (Ptrofs.repr SN_SURF)))) as [s0|] eqn:L1; try discriminate Hw;
      destruct (Mem.load Mint32 m0 P (u (Ptrofs.add on (Ptrofs.repr SN_NEXT)))) as [n0|] eqn:L2; try discriminate Hw;
      assert (V : Mem.valid_block m0 P)
        by (apply Mem.load_valid_access in L1; eapply Mem.valid_access_valid_block;
            eapply Mem.valid_access_implies; [ exact L1 | constructor ]);
      assert (LL : forall d, 0 <= d <= 4 -> Mem.load Mint32 m P (u (Ptrofs.add on (Ptrofs.repr d)))
                                            = Mem.load Mint32 m0 P (u (Ptrofs.add on (Ptrofs.repr d))))
        by (intros d Hd; apply L; right; left; exists no; split; [ exact Gc | split; [ | exact V ] ];
            exact (UnloadSi.hi_np no on d N ltac:(lia))).
    - apply ol_here. cbn [Mem.loadv] in *. rewrite <- LL by (unfold SN_SURF; lia). exact Hl.
    - cbn [Mem.loadv] in Hl. rewrite LL, L2 in Hl by (unfold SN_NEXT; lia). injection Hl as ->.
      destruct (OW.swalk P no m0 f nx) as [l'|] eqn:Hw'; [ | discriminate Hw ].
      apply ol_next with nx; [ exact L2 | exact (IH f l' Hw') ].
  Qed.

  Theorem FK_fl : forall bm m0 m, OW.obj_w ge bm m0 -> Genv.find_symbol ge OLP._gObjectPool = Some pool ->
    FK m0 m -> (forall bg pl k, Genv.find_symbol ge OLP._gMarioObject = Some bg -> 0 <= k < OW.NSLOT ->
      Mem.load Mint32 m0 bg 0 = Some (OW.slot_v pl k) -> pl = pool) -> fl_same ge m0 m.
  Proof.
    intros bm m0 m How Hp K Hmp. pose proof K as (_ & L).
    pose proof How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & C0).
    destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C0) as (P & no & so & HPn & _ & Gn & LY & SW).
    assert (Ls : forall id b ch z, In id fk_ids -> Genv.find_symbol ge id = Some b -> Mem.load ch m b z = Mem.load ch m0 b z)
      by (intros id b ch z Hi Hs; apply L; left; exists id; exact (conj Hi Hs)).
    split.
    - intros hd s x z h FH OL Hit.
      assert (F0 : floor_head ge m0 hd).
      { destruct FH as (id & bp & z1 & x1 & Hi & Hs & Rz & Rx & Ld). exists id, bp, z1, x1.
        do 4 (split; [ assumption | ]). cbn [Mem.loadv] in *.
        rewrite <- (Ls id bp _ _ (or_intror (or_intror (in_or_app part_ids vw_ids _ (or_introl Hi)))) Hs). exact Ld. }
      pose proof (floor_head_part _ _ _ F0) as (id & bp & o & Hi & Hs & Ld).
      destruct (SW id bp _ hd Hi Hs Ld) as (l & Hw & Fa).
      pose proof (ol_back m0 m P no K Gn hd s OL _ _ Hw) as O0.
      pose proof (OW.swalk_on_list P no m0 hd s O0 _ _ Hw) as Hin. rewrite Forall_forall in Fa.
      destruct (Fa _ Hin) as (os & -> & Hsp & Hobj).
      assert (V : Mem.valid_block m0 P).
      { destruct Hobj as [Hl | (k' & _ & Hl & _)]; apply Mem.load_valid_access in Hl;
          eapply Mem.valid_access_valid_block; (eapply Mem.valid_access_implies; [ exact Hl | constructor ]). }
      assert (LS : forall ch d, 0 <= d <= 48 -> Mem.load ch m P (u (Ptrofs.add os (Ptrofs.repr d)))
                                                = Mem.load ch m0 P (u (Ptrofs.add os (Ptrofs.repr d)))).
      { intros ch d Hd. apply L. right. left. exists no. split; [ exact Gn | split; [ | exact V ] ].
        exact (UnloadSi.hi_sp no so os d LY Hsp Hd). }
      split; [ exact F0 | split; [ exact O0 | split ] ].
      + refine (hit16_same m m0 P os x z h _ Hit). intros ch d D1 D2. apply LS. unfold SURFB in D2.
        pose proof (size_chunk_pos ch). lia.
      + cbn [sobj Mem.loadv]. symmetry. apply LS. lia.
    - intros bg pl k Hg Hk Lg. rewrite (Ls _ _ _ _ (or_introl eq_refl) Hg) in Lg.
      split; [ exact Lg | ]. pose proof (Hmp bg pl k Hg Hk Lg) as ->.
      split; apply L; right; right; left; (split; [ reflexivity | exists k; split; [ exact Hk | ] ]);
        change O_POSX with 160; change O_POSZ with 168; unfold OW.OSZ; cbn [size_chunk]; lia.
  Qed.
End CELLS.

(* ---- 3. the unload ---- *)
Section UNL.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Notation Pc := (ClearKeep.Pc lp bm bc oc0 SafeB).
  Variable pool : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.

  Lemma pc_ow : forall m, Pc m -> OW.obj_w G bm m.
  Proof. intros m (_ & _ & _ & _ & How). exact How. Qed.
  Lemma pc_nb : forall m, Pc m -> Ple (Genv.genv_next G) (Mem.nextblock m).
  Proof. intros m ((_ & _ & HM) & _). exact (mwf_real_nextbound lp bm bc oc0 SafeB m HM). Qed.

  (* unload_object on a listed slot *)
  Lemma unl_fk : forall la m rs i l1 k l2 t m' vr,
    Genv.find_symbol G OLP._gObjectListArray = Some la -> Pc m -> OW.rings m pool la = Some rs ->
    (i < OW.NLIST)%nat -> nth i rs [] = l1 ++ k :: l2 ->
    eval_funcall function_entry2 G m (Internal SO.f_unload_object) [OW.slot_v pool k] t m' vr -> FK G pool m m'.
  Proof.
    intros la m rs i l1 k l2 t m' vr Hl HP R Hi El H. pose proof HP as (_ & Hphi & _ & _ & How).
    pose proof How as (pool' & la' & fl & gol & gmo & sdp & gdi & rs0 & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
    rewrite (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) in R. injection R as ->.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    pose proof Hphi as (_ & _ & _ & _ & _ & _ & Hlvl).
    pose proof (proj1 (AudioInv.aud_w_eq G m) (lvl_w_aud G m Hlvl)) as AI.
    destruct (UnloadSharp.unload_sharp_real lp H12 pool la fl bpg Hp Hl S3 Hb m rs fs i l1 k l2 t m' vr
                (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)
                (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C) (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) Hi El
                (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C) AI (pc_nb m HP) H)
      as (_ & _ & _ & _ & _ & U).
    apply (FK_unch G pool _ m m' (pc_nb m HP) Hp U). intros b z n z' Cf Hz'.
    assert (W : forall id b', Genv.find_symbol G id = Some b' ->
              existsb (Pos.eqb id) (OLP._gObjectPool :: fk_ids) = false -> b <> b')
      by (intros id b' Hs Hn; exact (CF_ne G pool bm m id b' b z n How Hp Hs Hn Cf)).
    assert (Np : pool <> bpg)
      by (intros E; subst bpg; assert (E : OLP._gObjectPool = area._gObjParentGraphNode) by (eapply Genv.genv_vars_inj; eassumption);
          vm_compute in E; discriminate E).
    pose proof (W _ _ Hb ltac:(vm_compute; reflexivity)) as N1.
    pose proof (W _ _ Hl ltac:(vm_compute; reflexivity)) as N2.
    pose proof (W _ _ S3 ltac:(vm_compute; reflexivity)) as N3.
    assert (NS : CapAudio.ak lp UnloadObj.ws_u b z').
    { intros (g & Hg & Hs). refine (W g b Hs _ eq_refl). revert Hg. clear.
      intros Hg. assert (A : forallb (fun g => negb (existsb (Pos.eqb g) (OLP._gObjectPool :: fk_ids))) UnloadObj.ws_u = true)
        by (vm_compute; reflexivity).
      exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A g Hg)). }
    (* the slot fields the call writes *)
    assert (PS : b = pool -> (forall d n0, In (d, n0) UnloadSharp.UWL -> z' < k * OW.OSZ + d \/ k * OW.OSZ + d + n0 <= z')
                 /\ (forall j, z' < j * OW.OSZ + ObjWorld.G_PREV \/ j * OW.OSZ + ObjWorld.G_CHILD <= z')
                 /\ (forall j, z' < j * OW.OSZ + ObjWorld.O_NEXT \/ j * OW.OSZ + ObjWorld.O_PREV + 4 <= z')).
    { intros ->. destruct Cf as [(id & Hin & Hs) | [(no & Gc & _) | [(_ & k1 & Hk1 & Z1 & Z2) | (co & _ & Gd & _)]]].
      - exfalso. assert (E : id = OLP._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption). subst id.
        revert Hin. vm_compute. intros Hin. repeat (destruct Hin as [E | Hin]; [ discriminate E | ]). exact Hin.
      - exfalso. destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no2 & so2 & HPn & _ & (b2 & Hs2 & L2) & _).
        destruct Gc as (b1 & Hs1 & L1). rewrite Hs2 in Hs1. injection Hs1 as <-. rewrite L2 in L1. injection L1 as -> _.
        pose proof (Genv.genv_symb_range _ _ Hp) as R. unfold Plt, Ple in *. lia.
      - unfold OW.OSZ, ObjWorld.G_PREV, ObjWorld.G_CHILD, ObjWorld.O_NEXT, ObjWorld.O_PREV in *. split; [ | split ].
        + intros d n0 Hin. assert (Hd : 2 <= d /\ d + n0 <= 118).
          { unfold UnloadSharp.UWL, UnloadSharp.W1L, UnloadSharp.W2L in Hin. cbn [app In] in Hin.
            repeat (destruct Hin as [E | Hin]; [ injection E as <- <-; lia | ]). destruct Hin. }
          destruct (Z.lt_trichotomy k1 k) as [Hlt | [-> | Hgt]]; [ left; nia | right; lia | right; nia ].
        + intros j. destruct (Z.lt_trichotomy j k1) as [Hlt | [-> | Hgt]]; [ right; nia | right; lia | left; nia ].
        + intros j. destruct (Z.lt_trichotomy j k1) as [Hlt | [-> | Hgt]]; [ right; nia | right; lia | left; nia ].
      - exfalso. pose proof (Genv.genv_symb_range _ _ Hp) as R. unfold Plt, Ple in *. lia. }
    split; [ | split; [ | split; [ | exact NS ] ] ].
    - destruct (eq_block b pool) as [E | N]; [ right; exact (proj1 (PS E)) | left; exact N ].
    - intros [(E & j & _ & Hj) | (E & _)]; [ destruct (proj1 (proj2 (PS E)) j); lia | exact (N1 E) ].
    - intros [(E & j & _ & Hj) | [E | E]]; [ destruct (proj2 (proj2 (PS E)) j); lia | exact (N2 E) | exact (N3 E) ].
  Qed.

  (* the respawn OR *)
  Lemma resp_fk : forall la gco i m rs l1 k l2 t m' vr,
    Genv.find_symbol G OLP._gObjectListArray = Some la -> (i < OW.NLIST)%nat ->
    Genv.find_symbol G OLP._gCurrentObject = Some gco ->
    Pc m -> OW.rings m pool la = Some rs -> nth i rs [] = l1 ++ k :: l2 ->
    eval_funcall function_entry2 G m (Internal OLP.f_set_object_respawn_info_bits)
      [OW.slot_v pool k; Vint (Int.repr 255)] t m' vr -> FK G pool m m'.
  Proof.
    intros la gco i m rs l1 k l2 t m' vr Hl Hi Hg HP R El H.
    destruct (UnloadRows.slot_in lp pool la Hp Hl i Hi m rs l1 k l2 R El) as (Hk & Hin).
    destruct (UnloadLoop.resp_walk G (ObjLoop.cenv_olp lp H12) pool m k _ t m' vr Hk H)
      as [-> | (tt & bt & o & ch & ii & Lt & Hch & Li & St)]; [ apply FK_refl | ].
    destruct (UnloadRows.ow_at lp bm bc oc0 SafeB pool la Hp Hl m rs HP R) as (fl & gol & gmo & sdp & gdi & fs & S3 & C).
    destruct (OW.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ C k Hin) as (t0 & Lt0 & T1 & T2).
    rewrite Lt in Lt0. injection Lt0 as <-.
    apply (FK_store G pool _ _ _ _ _ _ St). intros b z n Cf.
    destruct Hch as [(E1 & ->) | (E2 & ->)].
    - destruct (T1 E1) as (b1 & o1 & Li1 & [(Sps & Eo) | (no1 & Gc & Ino)]); rewrite Li in Li1; injection Li1 as <- <-.
      + left. exact (CF_ne G pool bm m _ bt b z n (pc_ow m HP) Hp Sps ltac:(vm_compute; reflexivity) Cf).
      + destruct (eq_block b bt) as [-> | N]; [ right | left; exact N ].
        destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no2 & so2 & HPn & _ & (b2 & Hs2 & L2) & _).
        destruct Gc as (b1 & Hs1 & L1). rewrite Hs2 in Hs1. injection Hs1 as <-. rewrite L2 in L1. injection L1 as -> ->.
        destruct Cf as [(id & _ & Hs) | [(no & (b1 & Hs1 & L1) & Hz & _) | [(-> & _) | (co & (b1 & Hs1 & L1) & _ & -> & -> & _)]]].
        * exfalso. pose proof (Genv.genv_symb_range _ _ Hs) as R0. unfold Plt, Ple in *. lia.
        * rewrite Hs2 in Hs1. injection Hs1 as <-. rewrite L2 in L1. injection L1 as ->. cbn [size_chunk]. lia.
        * exfalso. pose proof (Genv.genv_symb_range _ _ Hp) as R0. unfold Plt, Ple in *. lia.
        * (* the respawn cell is off the Camera: cam_si *)
          pose proof HP as (_ & Ph & _). pose proof (FfWorld.lvl_w_cam _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Ph))))))) as Cw.
          destruct (proj1 (FfWorld.cam_w_pins _ _ Cw) b1 Hs1 bt co L1) as (ga & bad & oa & Sa & La & Lc).
          destruct (FfWorld.cam_w_si _ _ Cw ga bad oa Sa La) as (cb & co' & Lc2 & Sf). rewrite Lc in Lc2. injection Lc2 as <- <-.
          destruct (Sf b2 bt _ Hs2 L2) as [N | N]; [ exfalso; exact (N eq_refl) | ].
          unfold FfWorld.SI_SPAN, ObjWorld.SI_SPAN, FfWorld.CAM_SZ in *. cbn [size_chunk]. lia.
    - destruct (T2 E2) as (b1 & o1 & Li1 & Smo & _). rewrite Li in Li1. injection Li1 as <- <-.
      left. exact (CF_ne G pool bm m _ bt b z n (pc_ow m HP) Hp Smo ltac:(vm_compute; reflexivity) Cf).
  Qed.

  (* one list *)
  Lemma inlist_fk : forall la idx m t m' vr, (idx < 13)%nat ->
    Genv.find_symbol G OLP._gObjectListArray = Some la -> Pc m ->
    eval_funcall function_entry2 G m (Internal OLP.f_unload_deactivated_objects_in_list)
      [ObjLoop.head_v la idx] t m' vr -> Pc m' /\ FK G pool m m'.
  Proof.
    intros la idx m t m' vr Hidx Hl HP H.
    pose proof (UnloadSi.si_row_proved lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0) as Hsi.
    pose proof (UnloadPc.unl_row_proved lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0) as Hunl.
    pose proof (pc_ow m HP) as (pool' & la' & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & _ & _ & _ & _ & _ & C).
    rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
    destruct UnloadRows.dm_gco' as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp OLP.prog _ gd (ObjPhase.LO_olp lp H12) Hdm) as (gco & Hgco).
    assert (Hi : (idx < OW.NLIST)%nat) by (unfold OW.NLIST; exact Hidx).
    set (W := fun mx rx => UnloadRows.WU lp bm bc oc0 SafeB pool la mx rx /\ FK G pool m mx).
    destruct (UnloadLoop.inlist_ok G (ObjLoop.cenv_olp lp H12) pool la gco (UnloadRows.Hpl lp pool la Hp Hl) Hgco idx Hi W)
      with (m := m) (rs := rs) (t := t) (m' := m') (vr := vr) as (rs' & (HP' & _) & K).
    - intros mx rx ((_ & R) & _). exact R.
    - intros mx rx k my (WX & K) Hin St. split; [ exact (UnloadRows.Wg lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 pool la gco Hp Hl Hgco idx mx rx k my WX Hin St) | ].
      apply (FK_trans _ _ _ _ _ K). apply (FK_store G pool _ _ _ _ _ _ St). intros b z n Cf. left.
      exact (CF_ne G pool bm mx _ gco b z n (pc_ow mx (proj1 WX)) Hp Hgco ltac:(vm_compute; reflexivity) Cf).
    - intros b fd Hs Hf mx rx l1 k l2 t1 my vr1 (WX & K) El Ina Lg Hc.
      destruct (UnloadRows.Wresp lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsi pool la gco Hp Hl Hgco idx Hi
                  b fd Hs Hf mx rx l1 k l2 t1 my vr1 WX El Ina Lg Hc) as (WY & Lg' & Ina').
      split; [ split; [ exact WY | apply (FK_trans _ _ _ _ _ K) ] | exact (conj Lg' Ina') ].
      rewrite (ObjLoop.fun_olp lp H12 _ _ UnloadRows.dm_resp b fd Hs Hf) in Hc.
      exact (resp_fk la gco idx mx rx l1 k l2 t1 my vr1 Hl Hi Hgco (proj1 WX) (proj2 WX) El Hc).
    - intros b fd Hs Hf mx rx l1 k l2 t1 my vr1 (WX & K) El Ina Hc.
      split; [ exact (UnloadRows.Wunl lp H12 bm bc oc0 SafeB Hunl pool la Hp Hl idx Hi b fd Hs Hf mx rx l1 k l2 t1 my vr1 WX El Ina Hc) | ].
      apply (FK_trans _ _ _ _ _ K).
      rewrite (ObjPhase.fun_of lp SO.prog _ _ (linked12_LO_spawn_object lp H12) UnloadObj.dm_uo b fd Hs Hf) in Hc.
      exact (unl_fk la mx rx idx l1 k l2 t1 my vr1 Hl (proj1 WX) (proj2 WX) Hi El Hc).
    - split; [ exact (conj HP (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) | apply FK_refl ].
    - exact H.
    - exact (conj HP' K).
  Qed.

  Definition FBl (b : block) : Prop := Ple (Genv.genv_next G) b /\ ~ SafeB b.

  Theorem unl_FK : forall bf fd m vargs t m' vr,
    Genv.find_symbol G OLP._unload_deactivated_objects = Some bf ->
    Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> Pc m ->
    eval_funcall function_entry2 G m fd vargs t m' vr -> Pc m' /\ FK G pool m m'.
  Proof.
    intros bf fd m vargs t m' vr Hs Hf HP H.
    refine (UnloadKeep.unload_outer lp H12 bm (fun mx => Pc mx /\ FK G pool m mx) FBl _ _ _ _ _
              bf fd m vargs t m' vr Hs Hf (conj HP (FK_refl _ _ _)) H).
    - intros mx (HX & _). exact (pc_ow mx HX).
    - intros la idx mx t1 my vr1 Hidx Hl (HX & K) Hc.
      destruct (inlist_fk la idx mx t1 my vr1 Hidx Hl HX Hc) as (HY & K1). exact (conj HY (FK_trans _ _ _ _ _ K K1)).
    - intros mx b c my (HX & K) Hb St.
      split; [ exact (UnloadRows.ts_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 mx b c my HX Hb St) | ].
      apply (FK_trans _ _ _ _ _ K). apply (FK_store G pool _ _ _ _ _ _ St). intros b' z n Cf. left.
      exact (CF_ne G pool bm mx _ b b' z n (pc_ow mx HX) Hp Hb ltac:(vm_compute; reflexivity) Cf).
    - intros b mx my (Hbf & Hsf) (HX & K) (g & Hc & Hsy & Hgb) U.
      split; [ exact (BlindKeep.blind_pcS lp bm Hbm_sym bc oc0 SafeB Hbc_sym g mx my b Hc Hsy Hgb U Hsf _ _ (ClearKeep.ps_map lp mx my) HX) | ].
      apply (FK_trans _ _ _ _ _ K). apply (FK_unch G pool _ mx my (pc_nb mx HX) Hp U).
      intros b' z n i Cf _ ->.
      assert (NSy : forall id, Genv.find_symbol G id = Some b -> False).
      { intros id Hs'. pose proof (Genv.genv_symb_range _ _ Hs') as R. unfold Plt, Ple in *. lia. }
      destruct Cf as [(id & _ & Hs') | [(no & (b1 & Hs1 & L1) & _) | [(-> & _) | (no & (b1 & Hs1 & L1) & _)]]]; [ exact (NSy _ Hs') | | exact (NSy _ Hp) | ].
      all: exact (BlindKeep.rch g mx Hc Mint32 b1 0 b no (BlindKeep.mp_sym lp g Hsy _ _ Hs1) L1 Hgb).
    - intros mx m1 b (((_ & _ & HM) & Hphi & _) & _) Ha.
      pose proof Hphi as (_ & _ & _ & (Hgn & (d & FWF) & _) & _).
      pose proof (Mem.alloc_result _ _ _ _ _ Ha) as Eb. subst b.
      split; [ split | ].
      + exact Hgn.
      + intros Hsf. exact (Plt_strict _ (mwf_real_safe_valid lp bm bc oc0 SafeB mx HM _ Hsf)).
      + exact (ObjPhase.noref_fresh _ _ _ _ _ _ _ (ff_HC _ _ _ _ FWF) (ff_HS _ _ _ _ FWF) Ha).
  Qed.

  (* gMarioObject is a slot of this pool *)
  Lemma gmo_pool : forall m, Pc m -> forall bg pl k, Genv.find_symbol G OLP._gMarioObject = Some bg ->
    0 <= k < OW.NSLOT -> Mem.load Mint32 m bg 0 = Some (OW.slot_v pl k) -> pl = pool.
  Proof.
    intros m HP bg pl k Hg _ Lg.
    pose proof (pc_ow m HP) as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-. rewrite Hg in S5. injection S5 as <-.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (k' & _ & Lg' & _).
    rewrite Lg in Lg'. unfold OW.slot_v in Lg'. injection Lg' as -> _. reflexivity.
  Qed.

  Theorem unl_fl_same : forall bf fd m vargs t m' vr,
    Genv.find_symbol G OLP._unload_deactivated_objects = Some bf ->
    Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> Pc m ->
    eval_funcall function_entry2 G m fd vargs t m' vr -> Pc m' /\ fl_same G m m'.
  Proof.
    intros bf fd m vargs t m' vr Hs Hf HP H. destruct (unl_FK bf fd m vargs t m' vr Hs Hf HP H) as (HP' & K).
    exact (conj HP' (FK_fl G pool bm m m' (pc_ow m HP) Hp K (gmo_pool m HP))).
  Qed.

  (* the end of the object stage: the unload at m0, the platform read at a
     memory m that agrees with the unload's exit m1 on the cells (between the
     two calls update_objects writes only its own cycleCounts) *)
  Theorem mplat_unl : forall bf fd m0 vargs t m1 vr m t2 m' vr2 v l,
    Genv.find_symbol G OLP._unload_deactivated_objects = Some bf ->
    Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> Pc m0 ->
    eval_funcall function_entry2 G m0 fd vargs t m1 vr -> FK G pool m1 m -> OW.obj_w G bm m ->
    eval_funcall function_entry2 G m (Internal platform_displacement.f_update_mario_platform) [] t2 m' vr2 ->
    hold G m0 -> rd_view G m0 = Some v -> In l (v_lids v) -> live l = false ->
    forall bgp, Genv.find_symbol G platform_displacement._gMarioPlatform = Some bgp ->
      Mem.load Mint32 m' bgp 0 <> Some (OW.slot_v pool (l_k l)).
  Proof.
    intros bf fd m0 vargs t m1 vr m t2 m' vr2 v l Hs Hf HP H K1 How Hc HH RV Hin Dead.
    destruct (unl_FK bf fd m0 vargs t m1 vr Hs Hf HP H) as (HP1 & K0).
    pose proof (FK_trans _ _ _ _ _ K0 K1) as K.
    refine (mplat_lid lp H12 bm m0 m t2 m' vr2 v pool l Hc _ How HH RV _ Hp Hin Dead).
    - exact (Ple_trans _ _ _ (pc_nb m0 HP) (proj1 K)).
    - exact (FK_fl G pool bm m0 m (pc_ow m0 HP) Hp K (gmo_pool m0 HP)).
  Qed.
End UNL.
