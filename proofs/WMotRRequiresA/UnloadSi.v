(* ====================================================================== *)
(* UnloadSi (GOAL 2 objects, 2026-11-06): the respawn OR of               *)
(* unload_deactivated_objects into a SpawnInfo behaviorArg cell of the    *)
(* main-pool block P (ObjWorld.SI_SPAN, the 320 bytes below the node pool) *)
(* keeps the object phase's invariant (ClearKeep.Pc): UnloadRows.si_row.  *)
(*                                                                        *)
(* The cell's four bytes are a region (SIR), and the store is a change    *)
(* confined to it, so the generic keeps of a walk apply.  P may hold the  *)
(* node pool, the surface pool, the Camera, the animation buffer and the  *)
(* DMA table; what keeps the cell off them (2026-12-25):                  *)
(*   - the partition lists: their nodes are node-pool slots and their     *)
(*     surfaces surface-pool slots of P (ObjWorld.surf_obj_ok), all at or *)
(*     past the node pool (part_si);                                      *)
(*   - Mario's floor: off P or a surface-pool slot (ObjWorld.msurf_ok);   *)
(*   - the Camera: FfWorld.cam_si;                                        *)
(*   - the DMA table and the animation buffer: FfWorld.buf_si;            *)
(*   - the frame's other regions are globals' blocks or gObjectPool.      *)
(* mem_ok by ClearKeep.safe_store_dyn.                                    *)
(* ====================================================================== *)

From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load surface_collision object_list_processor level_update mario
  area camera.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs Require Import HeightInvariant WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FloorList RegRange FloorExec FloorHeight AirMatch FfWorld
  AnimData AnimWorld RenderKeep.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PollKeep PlatformKeep ClearKeep UnloadRows
  FfComplete AudioInv.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.

Notation u := Ptrofs.unsigned.

Lemma hi_np : forall no o d, OW.in_np no (u o) = true -> 0 <= d <= 8 -> u no <= u (Ptrofs.add o (Ptrofs.repr d)).
Proof.
  intros no o d N Hd. destruct (OW.in_np_spec _ _ N) as (N1 & _). pose proof (OW.in_np_lim _ _ N) as Sm.
  rewrite OW.uadd_small by (unfold OW.SNODE_SZ in *; lia). lia.
Qed.

Lemma lay_so : forall no so, OW.pool_lay no so -> u no <= u so.
Proof.
  intros no so (L & _). unfold OW.NP_SPAN, OW.NP_CAP, OW.SNODE_SZ in L. lia.
Qed.

Lemma hi_sp : forall no so o d, OW.pool_lay no so -> OW.in_sp so (u o) = true -> 0 <= d <= 48 ->
  u no <= u (Ptrofs.add o (Ptrofs.repr d)).
Proof.
  intros no so o d LY N Hd. pose proof (lay_so _ _ LY) as L.
  destruct (OW.in_sp_spec _ _ N) as (N1 & _). pose proof (OW.in_sp_lim _ _ N) as Sm.
  rewrite OW.uadd_small by (unfold OW.SURF_SZ in *; lia). lia.
Qed.

Lemma hi_sp0 : forall no so o, OW.pool_lay no so -> OW.in_sp so (u o) = true -> u no <= u o.
Proof.
  intros no so o LY N. pose proof (lay_so _ _ LY) as L. destruct (OW.in_sp_spec _ _ N) as (N1 & _). lia.
Qed.

Section SI.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Variables (P pool : block) (no so os : ptrofs) (i : int) (m m2 : mem).
  Notation zs := (u os).
  Hypothesis HP : Ple (Genv.genv_next G) P.
  Hypothesis HLY : OW.pool_lay no so.
  Hypothesis Hzs : 4 <= u no - zs <= OW.SI_SPAN.
  Hypothesis Hst : Mem.store Mint32 m P zs (Vint i) = Some m2.
  (* the surface clause of obj_w, at P *)
  Hypothesis HSW : forall id bp z hd, In id part_ids -> Genv.find_symbol G id = Some bp ->
    Mem.load Mint32 m bp z = Some hd ->
    exists l, OW.swalk P no m OW.SFUEL hd = Some l /\ Forall (OW.surf_obj_at P so pool m) l.

  Lemma LU : forall ch b z, b <> P -> Mem.load ch m2 b z = Mem.load ch m b z.
  Proof. intros ch b z N. eapply Mem.load_store_other; [ exact Hst | left; exact N ]. Qed.

  Lemma LHi : forall ch z, u no <= z -> Mem.load ch m2 P z = Mem.load ch m P z.
  Proof.
    intros ch z H.
    eapply Mem.load_store_other; [ exact Hst | right; right; cbn [size_chunk]; lia ].
  Qed.

  Lemma LG : forall ch b z, b <> P \/ u no <= z -> Mem.load ch m2 b z = Mem.load ch m b z.
  Proof.
    intros ch b z [N | H]; [ exact (LU ch b z N) | ].
    destruct (eq_block b P) as [-> | N]; [ exact (LHi ch z H) | exact (LU ch b z N) ].
  Qed.

  Lemma NB : Mem.nextblock m2 = Mem.nextblock m.
  Proof. exact (Mem.nextblock_store _ _ _ _ _ _ Hst). Qed.

  Lemma VB : forall b, Mem.valid_block m2 b <-> Mem.valid_block m b.
  Proof. intros b. unfold Mem.valid_block. rewrite NB. tauto. Qed.

  Lemma PM1 : forall b o k p, Mem.perm m b o k p -> Mem.perm m2 b o k p.
  Proof. intros b o k p H. exact (Mem.perm_store_1 _ _ _ _ _ _ Hst _ _ _ _ H). Qed.

  Lemma sym_ne : forall id b, Genv.find_symbol G id = Some b -> b <> P.
  Proof. intros id b Hs ->. pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Plt, Ple in *. lia. Qed.

  (* ---- the cell as a region of four bytes ---- *)
  Definition SIR : list (option val) := [Some (Vptr P os); Some (Vint (Int.repr 4))].

  Lemma roff_sir : forall b z n, b <> P \/ z + n <= u no - OW.SI_SPAN \/ u no <= z -> roff SIR b z n.
  Proof.
    intros b z n H. apply (roff_rng1 P os 4 b z n); [ split; [ lia | vm_compute; discriminate ] | ].
    destruct H as [N | H]; [ left; intros E; exact (N (eq_sym E)) | right ].
    clear - H Hzs. destruct H; [ right | left ]; lia.
  Qed.

  Lemma KR : keepR SIR m m2.
  Proof.
    intros ch b z _ R. apply (proj1 (roff_rng1 P os 4 b z _ ltac:(split; [ lia | vm_compute; discriminate ]))) in R.
    eapply Mem.load_store_other; [ exact Hst | ]. cbn [size_chunk].
    destruct R as [N | [R | R]]; [ left; intros E; exact (N (eq_sym E)) | right; right; exact R | right; left; exact R ].
  Qed.

  Lemma HnbS : Ple (Mem.nextblock m) (Mem.nextblock m2).
  Proof. rewrite NB. apply Ple_refl. Qed.

  Lemma HpS : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m2 b ofs k p.
  Proof. intros b ofs k p _. apply PM1. Qed.

  (* a global is no part of the region *)
  Lemma sir_sym : forall id b, Genv.find_symbol G id = Some b -> ~ rblk SIR b.
  Proof.
    intros id b Hs (o & [E | [E | []]]); [ | discriminate E ].
    injection E as E _. exact (sym_ne _ _ Hs (eq_sym E)).
  Qed.

  (* ---- the lists ---- *)
  Ltac sw_open Hw :=
    cbn [OW.swalk] in Hw;
    match type of Hw with context [Pos.eqb ?bn P && OW.in_np no (u ?on)] =>
      let E := fresh "E" in
      destruct (Pos.eqb bn P && OW.in_np no (u on)) eqn:E; [ | discriminate Hw ];
      let E1 := fresh "E1" in let N := fresh "N" in
      apply andb_prop in E as [E1 N]; apply Pos.eqb_eq in E1; subst bn
    end.

  (* a partition list is off any regions that no byte from the node pool on
     belongs to *)
  Lemma wf_reg : forall vs, (forall z n, u no <= z -> roff vs P z n) -> forall A f hd l,
    OW.swalk P no m f hd = Some l -> wf_list m A hd -> wf_off m vs hd.
  Proof.
    intros vs Hvs A f. induction f as [| f IH]; intros hd l Hw W; [ discriminate Hw | ].
    destruct W as [| bn on nx Hv Ha Hl W]; [ constructor | ].
    sw_open Hw. rewrite !OW.CM.load_eq in Hw. cbn [Mem.loadv] in Hl. rewrite Hl in Hw.
    destruct (Mem.load Mint32 m P (u (Ptrofs.add on (Ptrofs.repr SN_SURF)))); [ | discriminate Hw ].
    destruct (OW.swalk P no m f nx) as [l' |] eqn:Hw'; [ | discriminate Hw ].
    apply wo_cons with nx; [ exact Hv | | exact Hl | exact (IH nx l' Hw' W) ].
    intros d Hd. apply Hvs.
    apply hi_np; [ exact N | destruct Hd as [-> | ->]; unfold SN_NEXT, SN_SURF; lia ].
  Qed.

  Lemma ph_walk : forall hd, part_head G m hd ->
    exists l, OW.swalk P no m OW.SFUEL hd = Some l /\ Forall (OW.surf_obj_at P so pool m) l.
  Proof. intros hd (id & bp & o & Hin & Hs & Hl). exact (HSW id bp (u o) hd Hin Hs Hl). Qed.

  (* a surface on a partition list is a surface-pool slot of P *)
  Lemma ph_surf : forall hd s, part_head G m hd -> on_list m hd s ->
    exists o, s = Vptr P o /\ OW.in_sp so (u o) = true.
  Proof.
    intros hd s H O. destruct (ph_walk hd H) as (l & Hw & Fa).
    pose proof (OW.swalk_on_list P no m hd s O _ _ Hw) as Hin.
    destruct (proj1 (Forall_forall _ _) Fa s Hin) as (o & E & N & _). exists o. exact (conj E N).
  Qed.

  Lemma part_reg : forall vs, (forall z n, u no <= z -> roff vs P z n) ->
    (forall hd, part_head G m hd -> exists A, wf_list m A hd) -> part_off G m vs.
  Proof.
    intros vs Hvs HA hd Hh. destruct (ph_walk hd Hh) as (l & Hw & _). destruct (HA hd Hh) as (A & Wl). split.
    - exact (wf_reg vs Hvs _ _ _ _ Hw Wl).
    - intros b o O. destruct (ph_surf hd _ Hh O) as (o' & E & Ns). injection E as -> ->.
      apply Hvs. exact (hi_sp0 _ _ o' HLY Ns).
  Qed.

  (* so the partition is off the cell, whatever else P holds *)
  Lemma part_si : forall gp vs, Wff G m gp SZ_SURFACE vs -> part_off G m SIR.
  Proof.
    intros gp vs (_ & _ & _ & _ & _ & W6 & _). apply part_reg.
    - intros z n Hz. apply roff_sir. right; right. exact Hz.
    - intros hd Hh. eexists. exact (proj1 (W6 hd Hh)).
  Qed.

  (* ---- the frame's world fact and the floor data ---- *)
  Lemma Wff_x : forall gp vs, Wff G m gp SZ_SURFACE vs -> Wff G m gp SZ_SURFACE (vs ++ SIR).
  Proof.
    intros gp vs W.
    exact (Wff_ext G m gp vs SIR Logic.I (fun id bp _ Hs => sir_sym id bp Hs) (part_si gp vs W) W).
  Qed.

  Lemma Wff_s : forall gp vs, Wff G m gp SZ_SURFACE vs -> Wff G m gp SZ_SURFACE SIR.
  Proof.
    intros gp vs W. generalize (Wff_x gp vs W). apply Wff_mono.
    - intros b (o & Hin). exists o. apply in_or_app. right. exact Hin.
    - intros b z n R. exact (proj2 (proj1 (roff_app vs SIR b z n Logic.I) R)).
  Qed.

  Lemma Wff_si : forall gp vs, Wff G m gp SZ_SURFACE vs -> Wff G m2 gp SZ_SURFACE vs.
  Proof.
    intros gp vs W. apply (Wff_app_l G m2 gp SZ_SURFACE vs SIR Logic.I).
    apply (Wff_keep2 G m m2 (vs ++ SIR) HnbS HpS) with (gp := gp); [ | exact (fun b H => H) | exact (Wff_x gp vs W) ].
    intros ch b z Hv R. exact (KR ch b z Hv (proj2 (proj1 (roff_app vs SIR b z _ Logic.I) R))).
  Qed.

  Lemma wptr_si : wptr_kept G m m2.
  Proof. intros id b _ Hs. apply LU. exact (sym_ne id b Hs). Qed.

  Lemma floor_data_si : forall gp vs, Wff G m gp SZ_SURFACE vs -> world_data G m -> world_data G m2.
  Proof.
    intros gp vs W. exact (floor_data_keep2 G m m2 SIR HnbS HpS KR gp (Wff_s gp vs W) wptr_si).
  Qed.

  Lemma closed_si : forall gp, closed_by gp m -> closed_by gp m2.
  Proof.
    intros gp HC. destruct (gp P) as [[b' d] |] eqn:E.
    - destruct (closed_flat _ _ _ _ _ HC E) as (-> & ->).
      exact (store_mapped_closed gp m Mint32 P zs (Vint i) m2 HC E (Val.inject_int _ _) Hst).
    - exact (store_private_closed gp m Mint32 P zs (Vint i) m2 HC E Hst).
  Qed.

  (* ---- PhiW ---- *)
  Variable bm : block.
  Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Hypothesis Gsp : OW.gcell G surface_load._sSurfacePool Mint32 (Vptr P so) m.
  Hypothesis Gnp : OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m.

  Lemma Nbm : bm <> P.
  Proof. exact (sym_ne _ _ Hbm). Qed.

  Lemma LB : forall ch z, Mem.load ch m2 bm z = Mem.load ch m bm z.
  Proof. intros ch z. apply LU. exact Nbm. Qed.

  (* Mario's object and his collided objects are gObjectPool slots *)
  Lemma mobj_np : ffw G bm m -> forall mb mo, Mem.load Mint32 m bm 136 = Some (Vptr mb mo) ->
    mb <> P /\ forall i0 cb co, 0 <= i0 < 4 ->
      Mem.load Mint32 m mb (u mo + 120 + 4 * i0) = Some (Vptr cb co) -> cb <> P.
  Proof.
    intros (_ & (d & F) & _) mb mo Hl.
    pose proof (ff_Lo _ _ _ _ F) as Lo. change FFW_OBJ with 136 in Lo. rewrite Hl in Lo.
    injection Lo as Emb Emo.
    pose proof (sym_ne _ _ (ff_Spool _ _ _ _ F)) as N. rewrite <- Emb in N. split; [ exact N | ].
    intros i0 cb co Hi Hc. rewrite Emb, Emo in Hc. rewrite (ff_Co _ _ _ _ F i0 cb co Hi Hc), <- Emb. exact N.
  Qed.

  Lemma mobj_ex : ffw G bm m -> exists mb mo, Mem.load Mint32 m bm 136 = Some (Vptr mb mo) /\ mb <> P.
  Proof.
    intros Hf. pose proof Hf as (_ & (d & F) & _).
    pose proof (ff_Lo _ _ _ _ F) as Lo. change FFW_OBJ with 136 in Lo.
    exists (fw_bo d), (fw_oo d). split; [ exact Lo | exact (proj1 (mobj_np Hf _ _ Lo)) ].
  Qed.

  Lemma ffw_si : ffw G bm m -> ffw G bm m2.
  Proof.
    intros (Hgn & (d & F) & FD).
    assert (Nbo : fw_bo d <> P) by exact (sym_ne _ _ (ff_Spool _ _ _ _ F)).
    assert (Nab : fw_ab d <> P) by exact (sym_ne _ _ (ff_S5 _ _ _ _ F)).
    apply (ffw_rebuild G bm m m2 d (fw_gp d) F).
    - rewrite NB. exact Hgn.
    - rewrite NB. apply Ple_refl.
    - intros b H. exact H.
    - exact (closed_si _ (ff_HC _ _ _ _ F)).
    - exact wptr_si.
    - exact (Wff_si _ _ (ff_W _ _ _ _ F)).
    - exact (floor_data_si _ _ (ff_W _ _ _ _ F) FD).
    - intros ch b z Hr. apply LU.
      destruct Hr as [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | (-> & _)]]]]];
        first [ exact Nbm | exact Nbo | exact Nab ].
    - apply (ffw_surf_ok_kept G bm m m2 d F). intros z ch _. apply LB.
  Qed.

  (* the handstand animations' cells lie in the buffer *)
  Lemma buf_cells_fit : forall k rel ch v, In k hs_ids -> In (rel, ch, v) (buf_cells k) ->
    0 <= rel /\ rel + size_chunk ch <= BUFSZ.
  Proof.
    assert (A : forallb (fun k => forallb (fun x => let '(rel, ch, _) := x in
                  (0 <=? rel) && (rel + size_chunk ch <=? BUFSZ)) (buf_cells k)) hs_ids = true)
      by (vm_compute; reflexivity).
    intros k rel ch v Hk Hin.
    pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) A k Hk) _ Hin) as B. cbn beta iota in B.
    apply andb_prop in B as [B1 B2]. apply Z.leb_le in B1. apply Z.leb_le in B2. exact (conj B1 B2).
  Qed.

  (* the table's and the buffer's bytes are off the cell (FfWorld.buf_si) *)
  Lemma buf_sir : buf_si G m -> forall ab z n b o, Genv.find_symbol G mario._gMarioAnimsBuf = Some ab ->
    In (z, n) ab_ptrs -> Mem.load Mint32 m ab z = Some (Vptr b o) -> roff SIR b (u o) n.
  Proof.
    intros BS ab z n b o Sa Hin La. destruct Gnp as (bs & Ss & Ls).
    apply roff_sir. destruct (proj1 (BS ab z n b o Sa Hin La) bs P no Ss Ls) as [N | R];
      [ left; intros E; exact (N (eq_sym E)) | right; exact R ].
  Qed.

  Lemma anim_w_si : ffw G bm m -> buf_si G m -> AnimWorld.anim_w G bm m -> AnimWorld.anim_w G bm m2.
  Proof.
    intros Hf BS AW. pose proof Hf as (Hgn & (d & F) & FD).
    destruct AW as (ab & bga & bauc & btab & otab & bt & ot & mb & mo & B & ST).
    pose proof B as (Sab & Sga & _ & L0 & L8 & Lm & _).
    assert (Nmb : mb <> P) by exact (proj1 (mobj_np Hf mb mo Lm)).
    assert (Nab : ab <> P) by exact (sym_ne _ _ Sab).
    pose proof (buf_sir BS ab 0 TABSZ btab otab Sab (or_introl eq_refl) L0) as Rtab.
    pose proof (buf_sir BS ab 8 BUFSZ bt ot Sab (or_intror (or_introl eq_refl)) L8) as Rbt.
    assert (B' : anim_base G bm m2 ab bga bauc btab otab bt ot mb mo).
    { apply (anim_base_keep G bm m m2 (fw_gp d) SIR ab bga bauc btab otab bt ot mb mo B
               (Wff_s _ _ (ff_W _ _ _ _ F)) Rtab (sir_sym _ _ Sga) HnbS HpS KR);
        first [ apply LB | apply LU; exact Nab ]. }
    exists ab, bga, bauc, btab, otab, bt, ot, mb, mo. split; [ exact B' | ].
    intros a La Ia. rewrite LB in La.
    apply (anim_st_keep m m2 ab bga bt ot mb mo (ST a La Ia)).
    - apply LU. exact Nab.
    - intros o ch _. apply LU. exact Nmb.
    - intros k rel ch v Hk Hin. destruct (buf_cells_fit k rel ch v Hk Hin) as (R1 & R2).
      destruct (eq_block bt P) as [-> | N]; [ | apply LU; exact N ].
      apply (roff_rng1 P os 4 P _ _ ltac:(split; [ lia | vm_compute; discriminate ])) in Rbt.
      eapply Mem.load_store_other; [ exact Hst | right; cbn [size_chunk] ].
      destruct Rbt as [N | [R | R]]; [ exfalso; exact (N eq_refl) | right; lia | left; lia ].
  Qed.

  Lemma hi_si : Mem.valid_block m bm -> ffw G bm m ->
    height_invariant bm R_noA m -> height_invariant bm R_noA m2.
  Proof.
    intros Vb Hf (Hs & c & (H1 & H2 & H3 & H4 & H5 & H6 & bo & oo & H7 & H8) & Hb). split.
    - eapply action_sat_unchanged_on; [ | exact Vb | exact Hs ].
      eapply Mem.store_unchanged_on; [ exact Hst | ]. intros z _ [E _]. exact (Nbm (eq_sym E)).
    - exists c. split; [ | exact Hb ].
      change Mptr with Mint32 in H7.
      destruct (mobj_np Hf bo oo H7) as (Nbo & _).
      unfold read_cells. rewrite !LB. do 6 (split; [ assumption | ]).
      exists bo, oo. change Mptr with Mint32. rewrite (LU _ bo) by exact Nbo. exact (conj H7 H8).
  Qed.


  Lemma mo_si : ffw G bm m -> mobj_apart bm m -> mobj_apart bm m2.
  Proof.
    intros Hf Hmo mb mo Hl. rewrite LB in Hl.
    destruct (mobj_np Hf mb mo Hl) as (Nmb & _).
    destruct (Hmo mb mo Hl) as (P1 & P2 & P3). split; [ exact P1 | split ].
    - intros off sb oso Hoff Hl'. rewrite LB in Hl'. exact (P2 off sb oso Hoff Hl').
    - intros i0 cb co Hi Hl'. rewrite LU in Hl' by exact Nmb. exact (P3 i0 cb co Hi Hl').
  Qed.

  Lemma used_si : ffw G bm m -> used_ok bm m -> used_ok bm m2.
  Proof.
    intros Hf U a La. rewrite LB in La. destruct (U a La) as (U1 & U2).
    destruct (mobj_ex Hf) as (mb & mo & Lmo & Nmb).
    assert (LM : forall ch z, Mem.load ch m2 mb z = Mem.load ch m mb z) by (intros; apply LU; exact Nmb).
    assert (Ap : forall ub uo, used_apart bm m ub uo -> used_apart bm m2 ub uo).
    { intros ub uo (A1 & A2). split; [ exact A1 | ]. intros mb' mo' Hl. rewrite LB in Hl. exact (A2 mb' mo' Hl). }
    split.
    - intros Hp. destruct (U1 Hp) as (ub & uo & Lu & Lp & A & (S & PP) & V).
      destruct (PP mb mo Lmo) as (-> & _).
      exists mb, uo. split; [ rewrite LB; exact Lu | ].
      split; [ | split; [ exact (Ap _ _ A) | split ] ].
      + destruct Lp as (base & top & Hin & Ht & P1 & P2 & P3). exists base, top. rewrite !LM. auto.
      + split; [ exact S | ]. intros mb' mo' Hl. rewrite LB in Hl. change MARIOOBJ_OFF with 136 in Hl. rewrite Lmo in Hl. injection Hl as <- <-.
        destruct (PP mb mo Lmo) as (E & p & Lp2 & Fp & Rp). split; [ exact E | ].
        exists p. rewrite LM. exact (conj Lp2 (conj Fp Rp)).
      + intros w Lv. rewrite LB in Lv. exact (V w Lv).
    - intros Hcn. destruct (U2 Hcn) as (ub & uo & Lu & (y & Hin & P1) & A & (S & CP)).
      destruct (CP mb mo Lmo) as (-> & _).
      exists mb, uo. split; [ rewrite LB; exact Lu | ].
      split; [ exists y; rewrite LM; exact (conj Hin P1) | split; [ exact (Ap _ _ A) | ] ].
      split; [ exact S | ]. intros mb' mo' Hl. rewrite LB in Hl. change MARIOOBJ_OFF with 136 in Hl. rewrite Lmo in Hl. injection Hl as <- <-.
      destruct (CP mb mo Lmo) as (E & CC). split; [ exact E | ].
      intros i0 cb co Hi Hl2. rewrite LM in Hl2. exact (CC i0 cb co Hi Hl2).
  Qed.

  Lemma surf_tr : forall z v, OW.msurf_ok G bm m -> In z OW.MSURF -> Mem.load Mint32 m bm z = Some v ->
    forall b o, v = Vptr b o -> forall ch, Mem.load ch m2 b (u o) = Mem.load ch m b (u o).
  Proof.
    intros z v MS Hz Hl b o -> ch. destruct (MS z _ Hz Hl) as [E | (b' & o' & E & Hb)]; [ discriminate E | ].
    injection E as <- <-. apply LG. destruct (Hb P so Gsp) as [N | N]; [ left; exact N | right; exact (hi_sp0 _ _ o HLY N) ].
  Qed.

  Lemma world_si : OW.msurf_ok G bm m -> ffw G bm m -> wmotr_world bm m -> wmotr_world bm m2.
  Proof.
    intros MS Hf (Hw & Hc & Hfl & Hh & Hr & Hq & Ho).
    assert (SO : forall z, In z OW.MSURF -> forall v, Mem.load Mint32 m bm z = Some v ->
                   surface_ok m v -> surface_ok m2 v).
    { intros z Hz v Hl [E | (b & o & t & -> & Lt & Hin)]; [ left; exact E | right ].
      exists b, o, t. rewrite (surf_tr z _ MS Hz Hl b o eq_refl). exact (conj eq_refl (conj Lt Hin)). }
    split; [ | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ].
    - exact I.
    - exact I.
    - intros v Hl. rewrite LB in Hl. destruct (Hfl v Hl) as [Hn0 | (b & o & t & -> & Lt & Hin)]; [left; exact Hn0 | right].
      exists b, o, t. rewrite (surf_tr FLOOR_OFF _ MS ltac:(cbn; auto) Hl b o eq_refl).
      exact (conj eq_refl (conj Lt Hin)).
    - rewrite LB. exact Hh.
    - rewrite LB. exact Hr.
    - rewrite LB. exact Hq.
    - destruct Ho as (mb & mo & s & n & Hl & Ls & Hs & Ln & Hn & Hall).
      destruct (mobj_np Hf mb mo Hl) as (Nmb & Ncb).
      exists mb, mo, s, n. rewrite LB, !(LU _ mb) by exact Nmb.
      do 5 (split; [ assumption | ]).
      intros i0 v Hi Hl2. rewrite LU in Hl2 by exact Nmb. pose proof (Hall i0 v Hi Hl2) as Hok.
      destruct Hok as (cb & co & t & -> & Lt & Hin & Hp & Hc').
      assert (N : cb <> P) by (apply (Ncb i0 cb co); [ lia | exact Hl2 ]).
      assert (LC : forall ch z, Mem.load ch m2 cb z = Mem.load ch m cb z) by (intros; apply LU; exact N).
      exists cb, co, t. split; [ reflexivity | ]. rewrite LC. split; [ exact Lt | split; [ exact Hin | split ] ].
      + intros Ht. destruct (Hp Ht) as (base & top & Hi' & P1 & P2 & P3). exists base, top. rewrite !LC. auto.
      + intros Ht. destruct (Hc' Ht) as (y & Hi' & P1). exists y. rewrite LC. auto.
  Qed.

  (* the level cells: globals' blocks, and the Camera's cutscene byte (cam_si) *)
  Lemma lvl_w_si : lvl_w G m -> lvl_w G m2.
  Proof.
    intros LW. apply (lvl_w_unch_c G m m2); [ | | | | exact LW ].
    - intros b ch z [Hs | (id & _ & Hs)] _; apply LU;
        [ destruct (lvl_sym_ids _ _ Hs) as (id & _ & Hs'); exact (sym_ne _ _ Hs') | exact (sym_ne _ _ Hs) ].
    - intros cb co (ga & bad & o & Sg & Lg & Lc).
      destruct (cam_w_si G m (lvl_w_cam G m LW) ga bad o Sg Lg) as (cb' & co' & Lc' & Si).
      rewrite Lc in Lc'. injection Lc' as <- <-.
      destruct (eq_block cb P) as [-> | N]; [ | apply LU; exact N ].
      destruct Gnp as (bs & Ss & Ls).
      destruct (Si bs P no Ss Ls) as [N | R]; [ exfalso; exact (N eq_refl) | ].
      unfold CAM_SZ, SI_SPAN in R. pose proof Hzs as Z. unfold OW.SI_SPAN in Z.
      eapply Mem.load_store_other; [ exact Hst | right; cbn [size_chunk]; lia ].
    - intros ab Sa z _. apply LU. exact (sym_ne _ _ Sa).
    - apply (aud_w_unch G m m2); [ | exact (lvl_w_aud G m LW) ].
      intros b ch z (g & _ & Hs). apply LU. exact (sym_ne _ _ Hs).
  Qed.

  Lemma phiw_si : Mem.valid_block m bm -> OW.msurf_ok G bm m -> phiw lp bm m -> phiw lp bm m2.
  Proof.
    intros Vb MS (Hh & Hw & Hmo & Hf & Hu & Haw & Hlvl).
    exact (conj (hi_si Vb Hf Hh) (conj (world_si MS Hf Hw) (conj (mo_si Hf Hmo)
           (conj (ffw_si Hf) (conj (used_si Hf Hu) (conj (anim_w_si Hf (cam_w_buf _ _ (lvl_w_cam _ _ Hlvl)) Haw) (lvl_w_si Hlvl))))))).
  Qed.

  Lemma obj_w_si : OW.obj_w G bm m -> OW.obj_w G bm m2.
  Proof.
    assert (KR : forall P' no' so', Ple (Genv.genv_next G) P' ->
               OW.gcell G surface_load._sSurfacePool Mint32 (Vptr P' so') m ->
               OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P' no') m ->
               forall ch z, OW.pool_rng no' so' ch z ->
               Mem.load ch m2 P' z = Mem.load ch m P' z).
    { intros P' no' so' _ (b1 & S1 & L1) (b2 & S2 & L2) ch z Hz. apply LG. right.
      destruct Gsp as (b3 & S3 & L3). destruct Gnp as (b4 & S4 & L4).
      rewrite S1 in S3. injection S3 as <-. rewrite S2 in S4. injection S4 as <-.
      rewrite L1 in L3. injection L3 as _ ->. rewrite L2 in L4. injection L4 as _ ->.
      pose proof (lay_so _ _ HLY) as L. destruct Hz as [(Hz & _) | (Hz & _)]; lia. }
    assert (KG : forall id b, In id OW.surf_gids -> Genv.find_symbol G id = Some b ->
               forall ch z, Mem.load ch m2 b z = Mem.load ch m b z)
      by (intros id b _ Hs ch z; apply LU; exact (sym_ne _ _ Hs)).
    apply (PollKeep.obj_w_unch_s m m2 G bm).
    - intros id b _ Hs ch z. apply LU. exact (sym_ne _ _ Hs).
    - intros pl Hpl. split.
      + apply (OW.surf_obj_ok_ext G pl m m2 KG KR).
        intros k j _ _. apply LU. exact (sym_ne _ _ Hpl).
      + intros mv. apply (OW.cls_surf_ext G pl m m2 mv KG KR).
    - intros z _. apply LB.
    - intros s b _ Hs ch z. apply LU. exact (sym_ne _ _ Hs).
  Qed.

  Lemma plat_si : PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp m2.
  Proof.
    intros Hs bp v Hbp Hl. rewrite LU in Hl by exact (sym_ne _ _ Hbp).
    destruct (Hs bp v Hbp Hl) as [Hz | (pb & po & -> & Hpb & Hk & Hal)]; [ left; exact Hz | right ].
    exists pb, po. split; [ reflexivity | split; [ exact Hpb | split; [ | exact Hal ] ] ].
    intros k Hk0. cbn [Mem.loadv] in *. rewrite LU by exact (sym_ne _ _ Hpb). exact (Hk k Hk0).
  Qed.
End SI.

(* ---- THE ROW ---- *)
Section ROW.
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

  Theorem si_row_proved : UnloadRows.si_row lp bm bc oc0 SafeB.
  Proof.
    intros m bP no o i m2 HPc Gnp Ho Hst.
    pose proof HPc as (Ok & Hphi & HD & Hpl & How).
    pose proof Ok as (Vb & _ & HM).
    pose proof How as (pool & la & fl & gol & gmo & sdp & gdi & rs0 & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P' & no' & so & HP & Gsp & G1 & HLY & W).
    assert (E : P' = bP /\ no' = no).
    { destruct G1 as (b1 & Hs1 & L1). destruct Gnp as (b2 & Hs2 & L2).
      rewrite Hs1 in Hs2. injection Hs2 as <-. rewrite L1 in L2. injection L2 as E2 E3. exact (conj E2 E3). }
    destruct E as (-> & ->).
    pose proof (OW.ow_msurf _ _ _ _ _ _ _ _ _ _ _ _ C) as MS.
    assert (LU' : forall ch b z, b <> bP -> Mem.load ch m2 b z = Mem.load ch m b z)
      by (intros ch b z N; eapply LU; eassumption).
    assert (SN : forall id b, Genv.find_symbol G id = Some b -> b <> bP)
      by (intros id b Hs; eapply sym_ne; eassumption).
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - eapply ClearKeep.safe_store_dyn; eassumption.
    - eapply phiw_si; eassumption.
    - pose proof HM as (_ & _ & R2 & _).
      rewrite <- HD. unfold a_down_real.
      rewrite (LU' Mptr bm 156 (SN _ _ Hbm_sym)).
      destruct (Mem.load Mptr m bm 156) as [v |] eqn:E; [| reflexivity ].
      destruct v; try reflexivity.
      destruct (R2 _ _ eq_refl) as (-> & _).
      rewrite (LU' _ bc _ (SN _ _ Hbc_sym)). reflexivity.
    - refine (ClearKeep.ps_map lp _ _ Hpl _). clear Hpl. intros Hpl. eapply plat_si; eassumption.
    - eapply obj_w_si; eassumption.
  Qed.
End ROW.
