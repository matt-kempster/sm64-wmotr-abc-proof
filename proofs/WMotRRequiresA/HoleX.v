(* ======================================================================= *)
(* HoleX (GOAL 2, 2026-10-25): ProRows' hole, generalised to a set of     *)
(* global blocks and two more windows of Mario's object.                  *)
(*                                                                         *)
(* ProRows.HOLE keeps the frame world (FrameSplit.fworld) and the height  *)
(* cells across a call that changes only two region globals (xsym), the   *)
(* hole of Mario's state block (hz: m->flags, bytes 174..183) and one     *)
(* window of Mario's object between bytes 36 and 56.  HOLEX allows, on   *)
(* top of that:                                                           *)
(*   - any number of region globals (ProRows.xsym) and any globals of a   *)
(*     list XG none of whose ids is a world global (safe_ids: the blocks  *)
(*     a world fact reads or pins: gMarioStates, gObjectPool, the         *)
(*     animation list and data, gAreaData, the controller, the level     *)
(*     cells and the collision partition's arrays);                       *)
(*   - Mario's object's gfx.node.flags (bytes 2..3) and hitboxHeight      *)
(*     (bytes 508..511).                                                  *)
(* The changed globals are kept off the world by the frame world's own   *)
(* facts (FfWorld, 2026-10-25): the surfaces and the DMA buffer are       *)
(* dynamic blocks (ff_Spl, ff_Dbt), Mario's object is a gObjectPool slot  *)
(* (ff_Spool), m->controller is gControllers (ff_Sctl), a collided object *)
(* is a slot apart from Mario's (ff_Cd).  The world fact over the walk's  *)
(* regions extends over the changed globals (AnimWorld.Wff_global: a      *)
(* global is off every partition list).                                   *)
(* Consumer: HitboxRow (mario_update_hitbox_and_cap_model: the cap music  *)
(* globals, gBodyStates, the blink and hitboxHeight).                     *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require mario level_update object_list_processor area game_init camera
  audio_external mario_actions_moving.
From SM64.Proofs Require Import AGates SymbolicLinking RealFrameValue RealFrameLinked.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import TabDef.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec FfWorld ProRows.
From SM64.Proofs.WMotRRequiresA Require AnimWorld AnimKeep.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
Import ListNotations.

(* ---- the delayed-warp cells (2026-11-15) ----
   level_trigger_warp writes sDelayedWarpOp and sSourceWarpNodeId, two
   cells lvl_w's warp_w reads.  A hole may name them (XG below) when the
   caller shows warp_w after the call (LtwFrame.ltw_warp_w).
   sObjectCutscene (cam_w's cut_w, 2026-12-25) likewise: act_reading_sign's
   trigger_cutscene_dialog stores CUTSCENE_READ_MESSAGE into it; the caller
   shows cut_w after. *)
Definition warp_ids : list ident :=
  [level_update._sDelayedWarpOp; level_update._sSourceWarpNodeId; camera._sObjectCutscene].

Lemma not_warp_sym : forall (G : genv) id b, Genv.find_symbol G id = Some b ->
  existsb (Pos.eqb id) warp_ids = false -> ~ ablk G warp_ids b.
Proof.
  intros G id b Hs N (g & Hg & Hs').
  assert (E : g = id) by (eapply Genv.genv_vars_inj; [ exact Hs' | exact Hs ]). subst g.
  assert (Y : existsb (Pos.eqb id) warp_ids = true)
    by (apply existsb_exists; exists id; split; [ exact Hg | apply Pos.eqb_refl ]).
  congruence.
Qed.

Lemma cam_ids_not_warp : forall id, In id cam_ids ->
  Pos.eqb id camera._sObjectCutscene = false -> existsb (Pos.eqb id) warp_ids = false.
Proof.
  intros id Hin Nc. unfold cam_ids in Hin. cbn [In] in Hin.
  repeat (destruct Hin as [<- | Hin]; [ first [ vm_compute; reflexivity | vm_compute in Nc; discriminate Nc ] | ]).
  destruct Hin.
Qed.
Lemma tab_not_cut : forall t, In t tab_ids -> Pos.eqb t camera._sObjectCutscene = false.
Proof.
  assert (E : forallb (fun t => negb (Pos.eqb t camera._sObjectCutscene)) tab_ids = true) by (vm_compute; reflexivity).
  intros t Ht. pose proof (proj1 (forallb_forall _ _) E t Ht) as H. cbv beta in H. apply negb_true_iff in H. exact H.
Qed.
(* cut_w along an unchanged cell *)
Lemma cut_w_keep : forall (G : genv) m m',
  (forall b, Genv.find_symbol G camera._sObjectCutscene = Some b ->
     Mem.load Mint8unsigned m' b 0 = Mem.load Mint8unsigned m b 0) -> lvl_w G m -> cut_w G m'.
Proof. intros G m m' K HL b Hs. rewrite (K b Hs). exact (proj1 (lvl_w_cam G m HL) b Hs). Qed.

(* lvl_w through a step that may change the audio blocks, the two
   delayed-warp cells and sObjectCutscene, given aud_w, warp_w and cut_w after (FfWorld.lvl_w_unch_na
   with the warp cells left to the caller) *)
Lemma lvl_w_unch_ww : forall (G : genv) m m',
  (forall b ch z, lw_blk G m b -> ~ ablk G aud_ls_ids b -> ~ ablk G warp_ids b ->
     Mem.load ch m' b z = Mem.load ch m b z) ->
  ab_same G m m' ->
  aud_w G m' -> warp_w G m' -> cut_w G m' -> lvl_w G m -> lvl_w G m'.
Proof.
  intros G m m' U0 UA AD' WW' CT' ((L1 & LC) & L2 & _ & CW & AW & EW & CMW & _ & TW).
  assert (CM' : cam_w G m').
  { apply (cam_w_unch_x G m m'); [ | | | exact UA | exact CT' | exact AW | exact CMW ].
    - intros ga Sg. apply U0.
      + left. apply (lvl_sym_of G level_update._gCurrentArea ga); [ | exact Sg ].
        unfold lvl_ids; cbn [In]; auto 20.
      + apply (not_aud_sym G _ ga Sg). vm_compute. reflexivity.
      + apply (not_warp_sym G _ ga Sg). vm_compute. reflexivity.
    - intros id b ch z Hin Nc Hs.
      apply U0; [ right; left; exact (cam_sym_of G id b Hin Hs)
                | exact (not_aud_sym G id b Hs (cam_ids_not_aud id Hin))
                | exact (not_warp_sym G id b Hs (cam_ids_not_warp id Hin Nc)) ].
    - intros cb co Hb. pose proof Hb as (ga & bad & o & Sg & Lg & Lc).
      destruct (cam_w_cb G m CMW ga bad o Sg Lg) as (cb' & co' & Lc' & Pg & _).
      rewrite Lc in Lc'. injection Lc' as <- <-.
      apply U0; [ right; right; left; exists co; exact Hb | | ];
          intros (g & _ & Hs); pose proof (Genv.genv_symb_range _ _ Hs) as R; unfold Ple, Plt in *; lia. }
  assert (U' : forall id b, Genv.find_symbol G id = Some b -> In id lvl_ids ->
             existsb (Pos.eqb id) warp_ids = false -> forall ch z,
             Mem.load ch m' b z = Mem.load ch m b z)
    by (intros id b Hs Hin Nw ch z;
        exact (U0 b ch z (or_introl (lvl_sym_of G id b Hin Hs)) (not_aud_sym G id b Hs (lvl_ids_not_aud id Hin))
                 (not_warp_sym G id b Hs Nw))).
  assert (TW' : TABS G m').
  { apply (tabs_keep G m m'); [ | exact TW ]. intros b ch z (t & Ht & Hs).
    pose proof (tab_cam_ids t Ht) as Hin.
    apply U0; [ right; left; exact (cam_sym_of G t b Hin Hs)
              | exact (not_aud_sym G t b Hs (cam_ids_not_aud t Hin))
              | exact (not_warp_sym G t b Hs (cam_ids_not_warp t Hin (tab_not_cut t Ht))) ]. }
  clear CMW TW.
  Local Ltac uw U' H := rewrite (U' _ _ H ltac:(unfold lvl_ids; cbn [In]; auto 20) ltac:(vm_compute; reflexivity)).
  split; [| split; [| split; [ exact WW' | split]]].
  - split; intros b Hs; uw U' Hs; [ exact (L1 b Hs) | exact (LC b Hs) ].
  - intros b Hs. uw U' Hs. exact (L2 b Hs).
  - intros bc bp Sc Sp.
    destruct (CW bc bp Sc Sp) as (L24 & B16 & PA & P1 & P3 & DM & MX).
    pose proof (U' _ bc Sc ltac:(unfold lvl_ids; cbn [In]; auto 20) ltac:(vm_compute; reflexivity)) as Kc.
    pose proof (U' _ bp Sp ltac:(unfold lvl_ids; cbn [In]; auto 20) ltac:(vm_compute; reflexivity)) as Kp.
    split; [intros j Hj; rewrite !Kc; exact (L24 j Hj) |].
    split; [intros z Hz; rewrite Kc; exact (B16 z Hz) |].
    split; [intros k' n Hk' Hl; rewrite Kp in Hl; exact (PA k' n Hk' Hl) |].
    split; [intros b1 S1; uw U' S1; exact (P1 b1 S1) |].
    split; [intros b3 S3; uw U' S3; exact (P3 b3 S3) |].
    split; [intros bd Sd; uw U' Sd; exact (DM bd Sd) |].
    intros bx Sx; uw U' Sx; exact (MX bx Sx).
  - split; [ | split; [ split | exact (conj CM' (conj AD' TW')) ] ].
    + intros ga Sa. uw U' Sa. exact (AW ga Sa).
    + intros be Se. uw U' Se. exact (proj1 EW be Se).
    + intros be Se. uw U' Se. exact (proj2 EW be Se).
Qed.

Section HX.
  Variable lp : Clight.program.
  Variable bm : block.
  Notation ge := (lp_ge lp).

  (* the globals a world fact reads or pins *)
  Definition safe_ids : list ident :=
    [level_update._gMarioStates; mario._gMarioState; object_list_processor._gObjectPool;
     mario._gMarioAnimsBuf; game_init._gMarioAnims; area._gAreaData; mario._gControllers;
     (* cam_w's sObjectCutscene (FfWorld.cam_ids, 2026-11-01) *)
     camera._sObjectCutscene]
    ++ lvl_ids ++ part_ids
    (* cam_w's pin cells and surface-pool pointers (2026-11-02) *)
    ++ cam_ids.

  (* the changed globals besides the regions *)
  Variable XG : list ident.
  (* no world global, except the two delayed-warp cells (2026-11-15) and
     sObjectCutscene *)
  Hypothesis XGok : forallb (fun id => negb (existsb (Pos.eqb id) safe_ids)
                                       || existsb (Pos.eqb id) warp_ids) XG = true.

  Definition xg (b : block) : Prop := exists id, In id XG /\ Genv.find_symbol ge id = Some b.
  Definition chg (b : block) : Prop := xsym lp b \/ xg b.

  Lemma xg_not_safe : forall id b, Genv.find_symbol ge id = Some b ->
    existsb (Pos.eqb id) safe_ids = true -> existsb (Pos.eqb id) warp_ids = false -> ~ xg b.
  Proof.
    intros id b Hs T Wn (id' & Hin & Hs').
    assert (E : id' = id) by (eapply Genv.genv_vars_inj; [exact Hs' | exact Hs]). subst id'.
    pose proof (proj1 (forallb_forall _ _) XGok id Hin) as N. cbn beta in N.
    rewrite T, Wn in N. discriminate N.
  Qed.

  Lemma xg_dyn : forall b, Ple (Genv.genv_next ge) b -> ~ xg b.
  Proof.
    intros b P (id & _ & Hs). pose proof (Genv.genv_symb_range _ _ Hs) as L.
    unfold Plt, Ple in *. lia.
  Qed.

  Lemma nchg_safe : forall id b, Genv.find_symbol ge id = Some b ->
    existsb (Pos.eqb id) XIDS = false -> existsb (Pos.eqb id) safe_ids = true ->
    existsb (Pos.eqb id) warp_ids = false -> ~ chg b.
  Proof.
    intros id b Hs N T Wn [X | X].
    - exact (xsym_ne lp b id b X Hs N eq_refl).
    - exact (xg_not_safe id b Hs T Wn X).
  Qed.

  (* a global on neither list, world cell or not *)
  Lemma nchg_id : forall id b, Genv.find_symbol ge id = Some b ->
    existsb (Pos.eqb id) XIDS = false -> existsb (Pos.eqb id) XG = false -> ~ chg b.
  Proof.
    intros id b Hs N Nx [X | (id' & Hin & Hs')].
    - exact (xsym_ne lp b id b X Hs N eq_refl).
    - assert (E : id' = id) by (eapply Genv.genv_vars_inj; [exact Hs' | exact Hs]). subst id'.
      assert (T : existsb (Pos.eqb id) XG = true)
        by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]). congruence.
  Qed.

  (* a block lvl_w reads (its globals, or the Camera), other than the audio
     blocks (which XG may name: the cap music's load_sequence) and the
     delayed-warp cells, is unchanged here *)
  Lemma nchg_rd : forall m b, lvl_w ge m ->
    lw_blk ge m b \/ Genv.find_symbol ge mario._gMarioAnimsBuf = Some b ->
    ~ ablk ge aud_ls_ids b -> ~ ablk ge warp_ids b -> ~ chg b.
  Proof.
    intros m b Hl Hb Na Nw [(id & Hin & Hs) | (id & Hin & Hs)].
    - exact (lvl_rd_not_sym ge m b id b Hl Hb Hs (xids_rd id Hin) eq_refl).
    - destruct (lvl_rd_cases ge m b Hl Hb) as [(id' & Hin' & Hs') | NG]; [ | exact (NG id Hs) ].
      assert (E : id' = id) by (eapply Genv.genv_vars_inj; [ exact Hs' | exact Hs ]). subst id'.
      destruct (existsb (Pos.eqb id) aud_ls_ids) eqn:Ea.
      + apply Na. apply existsb_exists in Ea. destruct Ea as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
        exists id. split; [ exact Hx | exact Hs ].
      + pose proof (proj1 (forallb_forall _ _) XGok id Hin) as N. cbn beta in N.
        assert (I : forallb (fun x => existsb (Pos.eqb x) aud_ls_ids || existsb (Pos.eqb x) safe_ids) lvl_rd_ids = true)
          by (vm_compute; reflexivity).
        rewrite forallb_forall in I. pose proof (I id Hin') as Ii. rewrite Ea in Ii. cbn [orb] in Ii.
        rewrite Ii in N. cbn [negb orb] in N. apply Nw.
        apply existsb_exists in N. destruct N as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
        exists id. split; [ exact Hx | exact Hs ].
  Qed.

  (* the changed globals as a region list *)
  Fixpoint xgl_of (L : list ident) : list (option val) :=
    match L with
    | [] => []
    | id :: L' => match Genv.find_symbol ge id with
                  | Some b => Some (Vptr b Ptrofs.zero) :: xgl_of L'
                  | None => xgl_of L'
                  end
    end.

  Lemma rblk_xgl_of : forall L b, rblk (xgl_of L) b ->
    exists id, In id L /\ Genv.find_symbol ge id = Some b.
  Proof.
    induction L as [| id L IH]; intros b (o & Hin); [destruct Hin |].
    cbn [xgl_of] in Hin. destruct (Genv.find_symbol ge id) as [b'|] eqn:Hs.
    - destruct Hin as [E | Hin].
      + injection E as -> _. exists id. split; [left; reflexivity | exact Hs].
      + destruct (IH b (ex_intro _ o Hin)) as (id' & H1 & H2). exists id'. split; [right; exact H1 | exact H2].
    - destruct (IH b (ex_intro _ o Hin)) as (id' & H1 & H2). exists id'. split; [right; exact H1 | exact H2].
  Qed.

  Lemma xgl_of_rblk : forall L id b, In id L -> Genv.find_symbol ge id = Some b -> rblk (xgl_of L) b.
  Proof.
    induction L as [| id0 L IH]; intros id b Hin Hs; [destruct Hin |].
    cbn [xgl_of]. destruct Hin as [<- | Hin].
    - rewrite Hs. exists Ptrofs.zero. left. reflexivity.
    - destruct (IH id b Hin Hs) as (o & Ho). exists o.
      destruct (Genv.find_symbol ge id0); [right; exact Ho | exact Ho].
  Qed.

  Definition xgl : list (option val) := xgl_of XG.

  Lemma rblk_xgl : forall b, rblk xgl b -> xg b.
  Proof. intros b H. exact (rblk_xgl_of XG b H). Qed.

  Lemma xgl_ptr : forall L, allptr (xgl_of L).
  Proof.
    induction L as [| id L IH]; intros v Hin; [destruct Hin |].
    cbn [xgl_of] in Hin. destruct (Genv.find_symbol ge id) as [b |]; [| exact (IH v Hin)].
    destruct Hin as [<- | Hin]; [eexists; eexists; reflexivity | exact (IH v Hin)].
  Qed.

  Lemma xgl_hd : hd_ptr xgl.
  Proof. exact (allptr_hd _ (xgl_ptr XG)). Qed.

  (* each is a region of its own block (RegRange.wreg) *)
  Lemma xgl_wreg : forall b, xg b -> wreg xgl b.
  Proof.
    intros b (id & Hin & Hs). exact (allptr_wreg _ b (xgl_ptr XG) (xgl_of_rblk XG id b Hin Hs)).
  Qed.

  Lemma hx_app_or : forall a c b, rblk (a ++ c) b -> rblk a b \/ rblk c b.
  Proof.
    intros a c b (o & Hin). apply in_app_or in Hin as [H | H]; [left | right]; exists o; exact H.
  Qed.

  Lemma hx_app_l : forall a b, wreg a b -> wreg (a ++ xgl) b.
  Proof. intros a b H. exact (wreg_app_l a xgl b xgl_hd H). Qed.

  Lemma hx_app_r : forall a b, wreg xgl b -> wreg (a ++ xgl) b.
  Proof. intros a b H. exact (wreg_app_r a xgl b xgl_hd H). Qed.

  (* the world fact extends over the changed globals: none is a partition
     array, and a global is off every partition list *)
  Lemma Wff_xgl_of : forall L m gp vs, incl L XG ->
    Wff ge m gp SZ_SURFACE vs -> Wff ge m gp SZ_SURFACE (vs ++ xgl_of L).
  Proof.
    induction L as [| id L IH]; intros m gp vs Hi W.
    - cbn [xgl_of]. rewrite app_nil_r. exact W.
    - cbn [xgl_of]. destruct (Genv.find_symbol ge id) as [b|] eqn:Hs.
      + replace (vs ++ Some (Vptr b Ptrofs.zero) :: xgl_of L)
          with ((vs ++ [Some (Vptr b Ptrofs.zero)]) ++ xgl_of L) by (rewrite <- app_assoc; reflexivity).
        apply IH; [intros x Hx; apply Hi; right; exact Hx |].
        apply (AnimWorld.Wff_global ge m gp vs id b Ptrofs.zero Hs); [| exact W].
        intros Hp.
        assert (T : existsb (Pos.eqb id) safe_ids = true).
        { apply existsb_exists. exists id. split; [| apply Pos.eqb_refl].
          unfold safe_ids. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. exact Hp. }
        pose proof (proj1 (forallb_forall _ _) XGok id (Hi id (or_introl eq_refl))) as N. cbn beta in N.
        assert (PW : forallb (fun x => negb (existsb (Pos.eqb x) warp_ids)) part_ids = true)
          by (vm_compute; reflexivity).
        pose proof (proj1 (forallb_forall _ _) PW id Hp) as Wn. cbn beta in Wn.
        apply negb_true_iff in Wn. rewrite T, Wn in N. discriminate N.
      + apply IH; [intros x Hx; apply Hi; right; exact Hx | exact W].
  Qed.

  Lemma Wff_xgl : forall m gp vs, Wff ge m gp SZ_SURFACE vs -> Wff ge m gp SZ_SURFACE (vs ++ xgl).
  Proof. intros m gp vs W. exact (Wff_xgl_of XG m gp vs (incl_refl _) W). Qed.

  Section HOLEX.
    Variables (m m' : mem) (ob : block) (oo0 : ptrofs) (ow wl : Z).
    Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
    (* Mario's object, and the optional third window of it (ProRows.HOLE's;
       wl = 0 for none) *)
    Hypothesis OBJ : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr ob oo0).
    Hypothesis NBO : bm <> ob.
    Hypothesis OWL : 36 <= ow /\ 0 <= wl /\ ow + wl <= 56.
    Hypothesis NB : Ple (Mem.nextblock m) (Mem.nextblock m').
    Hypothesis PM : forall b o k p, Mem.perm m b o k p -> Mem.perm m' b o k p.

    (* a span of Mario's object (relative offset k, size s) off the windows *)
    Definition ohz (k s : Z) : Prop :=
      (k + s <= 2 \/ 4 <= k) /\ (k + s <= ow \/ ow + wl <= k) /\ (k + s <= 508 \/ 512 <= k).
    Definition ozx (b : block) (z s : Z) : Prop := b <> ob \/ ohz (z - Ptrofs.unsigned oo0) s.

    (* Mario's state off the flags hole and off invincTimer (bytes 38..39,
       level_trigger_warp's write; no world fact reads it) *)
    Definition hzi (z s : Z) : Prop := hz z s /\ (z + s <= 38 \/ 40 <= z).
    Ltac hsi := unfold hzi; split; hside.

    Hypothesis LD : forall ch b z, ~ chg b -> (b <> bm \/ hzi z (size_chunk ch)) ->
      ozx b z (size_chunk ch) -> Mem.load ch m' b z = Mem.load ch m b z.
    Hypothesis CLK : forall gp, closed_by gp m -> syms_mapped ge gp -> gp bm <> None ->
      exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m' /\ syms_mapped ge gp'.
    (* what MarioFoot.MFz names is kept, when XG has none of it (sObjectCutscene kept, or CUTSCENE_READ_MESSAGE) *)
    Theorem hx_MFz : ffw ge bm m -> lvl_w ge m -> MarioFoot.mf_free XG = true ->
      (existsb (Pos.eqb camera._sObjectCutscene) XG = false
       \/ forall b, Genv.find_symbol ge camera._sObjectCutscene = Some b ->
            Mem.load Mint8unsigned m' b 0 = Mem.load Mint8unsigned m b 0
            \/ Mem.load Mint8unsigned m' b 0 = Some (Vint MarioFoot.READ_MESSAGE)) ->
      (existsb (Pos.eqb camera._gCameraMovementFlags) XG = false \/ MarioFoot.flg_ok ge m m') ->
      (existsb (Pos.eqb MarioFoot.TSS) XG = false \/ MarioFoot.tnum_ok ge m m') ->
      MarioFoot.MFz ge bm m m'.
    Proof.
      intros Hf HL FR HC FG TG.
      assert (BM : forall ch z, hzi z (size_chunk ch) -> Mem.load ch m' bm z = Mem.load ch m bm z).
      { intros ch z H. apply (LD ch bm z); [| right; exact H | left; exact NBO].
        apply (nchg_safe _ _ Hbm); [vm_compute; reflexivity | | vm_compute; reflexivity].
        apply existsb_exists. exists level_update._gMarioStates. split; [left; reflexivity | apply Pos.eqb_refl]. }
      refine (proj1 (MarioFoot.mf_hole ge bm Hbm m m' ob oo0 (XIDS ++ XG) Hf HL NB OBJ _ _ _ _ _ _ _ _ _)).
      - rewrite MarioFoot.mf_free_app, FR. vm_compute. reflexivity.
      - destruct HC as [HC | HC]; [left | right; exact HC]. rewrite existsb_app. apply orb_false_iff. split; [vm_compute; reflexivity | exact HC].
      - intros ch b z _ N Nb O. apply LD; [| left; exact Nb |].
        + intros [(id & I & S) | (id & I & S)]; [exact (N id (in_or_app _ _ _ (or_introl I)) S) | exact (N id (in_or_app _ _ _ (or_intror I)) S)].
        + destruct O as [O | O]; [left; exact O | right]. unfold ohz. unfold MarioFoot.ocell in O. lia.
      - destruct FG as [FG | FG]; [left | right; exact FG]. rewrite existsb_app. apply orb_false_iff. split; [vm_compute; reflexivity | exact FG].
      - destruct TG as [TG | TG]; [left | right; exact TG]. rewrite existsb_app. apply orb_false_iff. split; [vm_compute; reflexivity | exact TG].
      - apply BM. unfold MARIOOBJ_OFF. hsi.
      - apply MarioFoot.us_keep. intros o Ho. apply BM. unfold MARIOOBJ_OFF, USED_OFF in Ho.
        destruct Ho as [-> | [-> | ->]]; hsi.
      - apply MarioFoot.st_same. intros o Ho. apply BM. destruct Ho as [-> | [-> | [-> | ->]]]; hsi.
      - apply BM. unfold FFW_BODY. hsi.
    Qed.
    (* ... and the time-stop word, when XG does not have it either *)
    Theorem hx_MFt : ffw ge bm m -> lvl_w ge m -> MarioFoot.mf_freet XG = true ->
      (existsb (Pos.eqb camera._sObjectCutscene) XG = false
       \/ forall b, Genv.find_symbol ge camera._sObjectCutscene = Some b ->
            Mem.load Mint8unsigned m' b 0 = Mem.load Mint8unsigned m b 0
            \/ Mem.load Mint8unsigned m' b 0 = Some (Vint MarioFoot.READ_MESSAGE)) ->
      (existsb (Pos.eqb camera._gCameraMovementFlags) XG = false \/ MarioFoot.flg_ok ge m m') ->
      MarioFoot.MFt ge bm m m' /\ MarioFoot.MF ge bm m m'.
    Proof.
      intros Hf HL FR HC FG.
      assert (BM : forall ch z, hzi z (size_chunk ch) -> Mem.load ch m' bm z = Mem.load ch m bm z).
      { intros ch z H. apply (LD ch bm z); [| right; exact H | left; exact NBO].
        apply (nchg_safe _ _ Hbm); [vm_compute; reflexivity | | vm_compute; reflexivity].
        apply existsb_exists. exists level_update._gMarioStates. split; [left; reflexivity | apply Pos.eqb_refl]. }
      apply (MarioFoot.mf_hole_t ge bm Hbm m m' ob oo0 (XIDS ++ XG) Hf HL NB OBJ).
      - unfold MarioFoot.mf_freet in *. apply andb_true_iff in FR as (FR & NT). apply negb_true_iff in NT.
        rewrite MarioFoot.mf_free_app, FR, existsb_app. apply andb_true_intro. split; [vm_compute; reflexivity |].
        apply negb_true_iff, orb_false_iff. split; [vm_compute; reflexivity | exact NT].
      - destruct HC as [HC | HC]; [left | right; exact HC]. rewrite existsb_app. apply orb_false_iff. split; [vm_compute; reflexivity | exact HC].
      - intros ch b z _ N Nb O. apply LD; [| left; exact Nb |].
        + intros [(id & I & S) | (id & I & S)]; [exact (N id (in_or_app _ _ _ (or_introl I)) S) | exact (N id (in_or_app _ _ _ (or_intror I)) S)].
        + destruct O as [O | O]; [left; exact O | right]. unfold ohz. unfold MarioFoot.ocell in O. lia.
      - destruct FG as [FG | FG]; [left | right; exact FG]. rewrite existsb_app. apply orb_false_iff. split; [vm_compute; reflexivity | exact FG].
      - intros o Ho. apply BM. unfold MARIOOBJ_OFF, USED_OFF in Ho.
        destruct Ho as [-> | [-> | ->]]; hsi.
      - intros o Ho. apply BM. destruct Ho as [-> | [-> | [-> | ->]]]; hsi.
    Qed.
    Corollary hx_MF : ffw ge bm m -> lvl_w ge m -> MarioFoot.mf_freet XG = true ->
      (existsb (Pos.eqb camera._sObjectCutscene) XG = false
       \/ forall b, Genv.find_symbol ge camera._sObjectCutscene = Some b ->
            Mem.load Mint8unsigned m' b 0 = Mem.load Mint8unsigned m b 0
            \/ Mem.load Mint8unsigned m' b 0 = Some (Vint MarioFoot.READ_MESSAGE)) ->
      (existsb (Pos.eqb camera._gCameraMovementFlags) XG = false \/ MarioFoot.flg_ok ge m m') ->
      MarioFoot.MF ge bm m m'.
    Proof. intros A B C D E. exact (proj2 (hx_MFt A B C D E)). Qed.
    (* Mario's hitboxHeight (bytes 508..511, inside the hole) after: 100.0f
       or 160.0f (FfWorld.ff_HH) *)
    Hypothesis HHX : ffw_hh m' ob oo0.

    Lemma NCbm : ~ chg bm.
    Proof.
      apply (nchg_safe _ _ Hbm); [vm_compute; reflexivity | | vm_compute; reflexivity].
      apply existsb_exists. exists level_update._gMarioStates. split; [left; reflexivity | apply Pos.eqb_refl].
    Qed.

    Lemma LXz : forall ch b z, b <> bm -> ~ chg b -> ozx b z (size_chunk ch) ->
      Mem.load ch m' b z = Mem.load ch m b z.
    Proof. intros ch b z H1 H2 H3. exact (LD ch b z H2 (or_introl H1) H3). Qed.

    Lemma LXm : forall ch z, hzi z (size_chunk ch) -> Mem.load ch m' bm z = Mem.load ch m bm z.
    Proof. intros ch z H. exact (LD ch bm z NCbm (or_intror H) (or_introl NBO)). Qed.

    Lemma ozx_ne : forall b z s, b <> ob -> ozx b z s.
    Proof. intros b z s H. left. exact H. Qed.

    Lemma ozx_k : forall k s, ohz k s -> ozx ob (Ptrofs.unsigned oo0 + k) s.
    Proof. intros k s H. right. replace (Ptrofs.unsigned oo0 + k - Ptrofs.unsigned oo0) with k by lia. exact H. Qed.

    Lemma ozx_span : forall co k s, Ptrofs.unsigned co + 608 <= Ptrofs.unsigned oo0
        \/ Ptrofs.unsigned oo0 + 608 <= Ptrofs.unsigned co ->
      0 <= k -> 0 <= s -> k + s <= 608 -> ozx ob (Ptrofs.unsigned co + k) s.
    Proof. intros co k s H K1 K0 K2. right. unfold ohz. pose proof OWL. destruct H; lia. Qed.

    Ltac hxm := rewrite LXm by hsi.
    Ltac hxm_in H := rewrite LXm in H by hsi.
    Ltac ok_t := unfold ohz, O_INTERACT_STATUS, NUMCOLL_OFF, COLL_OFF, RAW_OFF, POLEPOS_OFF,
                   FFW_COLL, FFW_THROW, FFW_HD, OFS_GFXY, RAW_OFF; cbn [size_chunk]; pose proof OWL; lia.

    (* the world's pointers are off the changes *)
    Lemma hx_facts : ffw ge bm m ->
      ob <> bm /\ ~ chg ob
      /\ (forall sb so,
            Mem.load Mint32 m bm FLOOR_OFF = Some (Vptr sb so) -> sb <> bm /\ ~ chg sb /\ sb <> ob)
      /\ (forall bc oc, Mem.load Mint32 m bm FFW_CTL = Some (Vptr bc oc) -> bc <> bm /\ ~ chg bc /\ bc <> ob).
    Proof.
      intros (_ & EX & _). ffw_unpack EX.
      assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      rewrite OBJ in Lo'. injection Lo' as E1 E2. subst bo oo.
      match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
      assert (NR : forall b z n, roff rl b z n -> b <> bm /\ ~ xsym lp b /\ b <> ob).
      { intros b z n Hn. split; [| split].
        - intros ->. apply (wreg_off _ _ _ _ Hn). exact (ffw_wregF_bm _ _ _ _ FWF).
        - intros X. apply (wreg_off _ _ _ _ Hn). pose proof (xsym_ffw lp bm b m _ X FWF) as (R & _). ffw_simpl_in R. exact R.
        - intros ->. apply (wreg_off _ _ _ _ Hn). exact (ffw_wregF_bo _ _ _ _ FWF). }
      assert (Sf : forall sb z n, Ple (Genv.genv_next ge) sb -> roff rl sb z n ->
                sb <> bm /\ ~ chg sb /\ sb <> ob).
      { intros sb z n P Hn. destruct (NR sb _ _ Hn) as (A & B & C). split; [exact A |]. split; [| exact C].
        intros [X | X]; [exact (B X) | exact (xg_dyn sb P X)]. }
      split; [exact D1 |]. split; [| split].
      - intros [X | X].
        + pose proof (xsym_ffw lp bm ob m _ X FWF) as (_ & N & _). ffw_simpl_in N. exact (N eq_refl).
        + refine (xg_not_safe _ _ Spool _ _ X); vm_compute; reflexivity.
      - intros sb so Hl. change FLOOR_OFF with FFW_FLOOR in Hl. apply (Sf sb (Ptrofs.unsigned so) SZ_SURFACE).
        + exact (Spl sb so Hl).
        + rewrite Lf in Hl. injection Hl as ->.
          destruct Wf as [(b' & o' & E & _ & _ & _ & Nr) | E]; [| exfalso; congruence]. injection E as <- <-. exact Nr.
      - intros bc oc Hl. rewrite Lc in Hl. injection Hl as ->.
        destruct Wc as (b' & o' & E & _ & _ & _ & Nr). injection E as <- _.
        destruct (NR bc _ _ Nr) as (A & B & C). split; [exact A |]. split; [| exact C].
        intros [X | X]; [exact (B X) |].
        refine (xg_not_safe _ _ (Sctl bc oc eq_refl) _ _ X); vm_compute; reflexivity.
    Qed.

    (* the height cells *)
    Lemma hx_cells : forall c, 40 <= ow \/ ow + wl <= 36 ->
      ffw ge bm m -> read_cells bm m c -> read_cells bm m' c.
    Proof.
      intros c HG Hf (H1 & H2 & H3 & H4 & H5 & H6 & bo & oo & H7 & H8).
      destruct (hx_facts Hf) as (O1 & O2 & _).
      split; [hxm; exact H1 |]. split; [hxm; exact H2 |]. split; [hxm; exact H3 |].
      split; [hxm; exact H4 |]. split; [hxm; exact H5 |]. split; [hxm; exact H6 |].
      exists bo, oo. split; [hxm; exact H7 |].
      assert (H7' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact H7.
      rewrite OBJ in H7'. injection H7' as <- <-.
      rewrite LXz; [exact H8 | exact O1 | exact O2 |].
      apply ozx_k. unfold ohz, OFS_GFXY. cbn [size_chunk]. pose proof OWL. lia.
    Qed.

    Lemma hx_fresh : fresh bm m -> fresh bm m'.
    Proof.
      intros (H & I & N). split.
      - intros y fh Ly Lf. hxm_in Ly. hxm_in Lf.
        destruct (H y fh Ly Lf) as (A & [B | B]); (split; [exact A |]);
          [left; hxm; exact B | right; exact B].
      - split; [apply (inputs_ok_keep bm m m'); [hxm; reflexivity | hxm; reflexivity | exact I] |].
        apply (floor_nn_keep bm m m'); [hxm; reflexivity | exact N].
    Qed.

    (* the frame world's own fact *)
    Lemma hx_ffw : ffw ge bm m -> ffw ge bm m'.
    Proof.
      intros Hf. pose proof Hf as (Hgn & EX & FD).
      destruct (hx_facts Hf) as (O1 & O2 & _).
      ffw_unpack EX.
      assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      rewrite OBJ in Lo'. injection Lo' as E1 E2. subst bo oo.
      match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
      assert (NR : forall b z n, roff (rl ++ xgl) b z n -> b <> bm /\ ~ chg b /\ b <> ob).
      { intros b z n Hn. split; [| split].
        - intros ->. apply (wreg_off _ _ _ _ Hn). apply hx_app_l. exact (ffw_wregF_bm _ _ _ _ FWF).
        - intros [X | X].
          + apply (wreg_off _ _ _ _ Hn). apply hx_app_l. pose proof (xsym_ffw lp bm b m _ X FWF) as (R & _). ffw_simpl_in R. exact R.
          + apply (wreg_off _ _ _ _ Hn). apply hx_app_r. exact (xgl_wreg b X).
        - intros ->. apply (wreg_off _ _ _ _ Hn). apply hx_app_l. exact (ffw_wregF_bo _ _ _ _ FWF). }
      assert (Hperm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p)
        by (intros b ofs k p _ Hp; exact (PM b ofs k p Hp)).
      assert (Hld : keepR (rl ++ xgl) m m').
      { intros ch b z _ Nr. destruct (NR b _ _ Nr) as (A & B & C). exact (LXz ch b z A B (ozx_ne _ _ _ C)). }
      assert (W1 : Wff ge m gp SZ_SURFACE (rl ++ xgl)) by exact (Wff_xgl m gp rl W).
      destruct (CLK gp HC HS HM) as (gp' & Hinc & HC' & HS').
      assert (W2 : Wff ge m' gp' SZ_SURFACE (rl ++ xgl))
        by exact (Wff_keep2 ge m m' (rl ++ xgl) NB Hperm Hld gp gp' Hinc W1).
      assert (Nab : ab <> bm) by exact (AnimKeep.symne_ids ge _ _ _ _ S5 Hbm eq_refl).
      assert (Cab : ~ chg ab) by (apply (nchg_safe _ _ S5); vm_compute; reflexivity).
      assert (Nabo : ab <> ob) by exact (proj1 (D4 ab ltac:(left; cbn; auto 10))).
      assert (WK : wptr_kept ge m m').
      { intros id b Hin Hs.
        assert (NSy : forall id', Genv.find_symbol ge id' = Some b -> Pos.eqb id' id = true)
          by (intros id' Hs'; rewrite (Genv.genv_vars_inj _ _ _ Hs' Hs); apply Pos.eqb_refl).
        apply LXz.
        - intros ->. pose proof (NSy _ Hbm) as E.
          unfold wptr_ids in Hin. cbn [In] in Hin.
          repeat (destruct Hin as [<- | Hin]; [vm_compute in E; discriminate E |]). destruct Hin.
        - unfold wptr_ids in Hin. cbn [In] in Hin.
          repeat (destruct Hin as [<- | Hin]; [apply (nchg_safe _ _ Hs); vm_compute; reflexivity |]). destruct Hin.
        - apply ozx_ne. intros ->. pose proof (NSy _ Spool) as E.
          unfold wptr_ids in Hin. cbn [In] in Hin.
          repeat (destruct Hin as [<- | Hin]; [vm_compute in E; discriminate E |]). destruct Hin. }
      apply (ffw_rebuild_hh ge bm m m' _ gp' FWF (Ple_trans _ _ _ Hgn NB) NB Hinc HC' WK).
      - exact (AnimWorld.Wff_app_l ge m' gp' SZ_SURFACE rl xgl xgl_hd W2).
      - exact (floor_data_keep2 ge m m' (rl ++ xgl) NB Hperm Hld gp W1 WK FD).
      - intros ch b z Hr Nh. ffw_read_split Hr;
          first [ solve [apply LXm; hsi]
                | solve [exact (LXz Mint32 ab 8 Nab Cab (ozx_ne _ _ _ Nabo))]
                | solve [rewrite <- Z.add_assoc; apply LXz; [exact O1 | exact O2 |]; apply ozx_k; ok_t]
                | solve [apply LXz; [exact O1 | exact O2 |]; apply ozx_k; ok_t]
                | solve [exfalso; apply Nh; split; [reflexivity |]; split; reflexivity] ].
      - exact HHX.
      - apply (ffw_surf_ok_kept ge bm m m' _ FWF). intros z ch Hin. apply LXm.
        unfold ffw_surf_cells in Hin. cbn [In] in Hin.
        destruct Hin as [E | [E | [E | []]]]; injection E as <- <-; hsi.
    Qed.

    (* a collided object a whole Object away from Mario's *)
    Lemma hx_coll : forall co, ob <> bm -> ~ chg ob ->
      Ptrofs.unsigned co + 608 <= Ptrofs.unsigned oo0 \/ Ptrofs.unsigned oo0 + 608 <= Ptrofs.unsigned co ->
      coll_obj_ok m (Vptr ob co) -> coll_obj_ok m' (Vptr ob co).
    Proof.
      intros co N1 N2 Sp (b & o & t & E & Lt & Hin & Hp & Hc). injection E as <- <-.
      assert (K : forall ch k, size_chunk ch = 4 ->
                  k = O_POSY \/ k = O_INTERACT_TYPE \/ k = HITBOX_H_OFF \/ k = HITBOX_DOWN_OFF ->
                  Mem.load ch m' ob (Ptrofs.unsigned co + k) = Mem.load ch m ob (Ptrofs.unsigned co + k)).
      { intros ch k Hs Hk. apply LXz; [exact N1 | exact N2 |]. rewrite Hs.
        apply ozx_span; [exact Sp | | lia |];
          unfold O_POSY, O_INTERACT_TYPE, HITBOX_H_OFF, HITBOX_DOWN_OFF, RAW_OFF in Hk; lia. }
      exists ob, co, t. split; [reflexivity |].
      split; [rewrite K; [exact Lt | reflexivity | right; left; reflexivity] |].
      split; [exact Hin |]. split.
      - intros Ht. destruct (Hp Ht) as (base & top & Hi & P1 & P2 & P3).
        exists base, top. split; [exact Hi |]. rewrite !K by (reflexivity || tauto). tauto.
      - intros Ht. destruct (Hc Ht) as (y & Hi & P1).
        exists y. split; [exact Hi |]. rewrite K by (reflexivity || tauto). exact P1.
    Qed.

    Lemma hx_world : ffw ge bm m -> wmotr_world bm m -> wmotr_world bm m'.
    Proof.
      intros Hf (Hw & Hc & Hfl & Hh & Hr & Hq & Ho).
      pose proof Hf as (_ & EX & _).
      destruct (hx_facts Hf) as (O1 & O2 & As & _).
      ffw_unpack EX.
      assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      rewrite OBJ in Lo'. injection Lo' as E1 E2. subst bo oo.
      split; [| split; [| split; [| split; [| split; [| split]]]]].
      - exact I.
      - exact I.
      - intros v Hl. hxm_in Hl. destruct (Hfl v Hl) as [Hn0 | (b & o & t & -> & Lt & Hin)]; [left; exact Hn0 | right].
        exists b, o, t. split; [reflexivity |]. split; [| exact Hin].
        destruct (As b o Hl) as (N1 & N2 & N3).
        rewrite LXz by (first [assumption | apply ozx_ne; exact N3]). exact Lt.
      - hxm. exact Hh.
      - hxm. exact Hr.
      - hxm. exact Hq.
      - destruct Ho as (mb & mo & s & n & Hl & Ls & Hs & Ln & Hn & Hall).
        rewrite OBJ in Hl. injection Hl as <- <-.
        exists ob, oo0, s, n. split; [hxm; exact OBJ |].
        split; [rewrite LXz; [exact Ls | exact O1 | exact O2 |]; apply ozx_k; ok_t |].
        split; [exact Hs |].
        split; [rewrite LXz; [exact Ln | exact O1 | exact O2 |]; apply ozx_k; ok_t |].
        split; [exact Hn |].
        intros i v Hi Hl2. assert (Hi4 : 0 <= i < 4) by lia.
        rewrite LXz in Hl2; [| exact O1 | exact O2 | rewrite <- Z.add_assoc; apply ozx_k; ok_t].
        pose proof (Hall i v Hi Hl2) as Hok. pose proof Hok as (cb & co & t & -> & _).
        change COLL_OFF with FFW_COLL in Hl2.
        pose proof (Co i cb co Hi4 Hl2) as Ecb. subst cb.
        exact (hx_coll co O1 O2 (Cd i ob co Hi4 Hl2) Hok).
    Qed.


    Lemma hx_mobj : ffw ge bm m -> mobj_apart bm m -> mobj_apart bm m'.
    Proof.
      intros Hf Hmo mb mo Hl.
      destruct (hx_facts Hf) as (O1 & O2 & _).
      hxm_in Hl.
      assert (Hl0 := Hl). rewrite OBJ in Hl0. injection Hl0 as <- <-.
      destruct (Hmo ob oo0 Hl) as (P1 & P2 & P3).
      split; [exact P1 |]. split.
      - intros off sb so Hoff Hl'.
        destruct Hoff as [-> | [-> | ->]]; hxm_in Hl';
          [exact (P2 WALL_OFF sb so (or_introl eq_refl) Hl')
          | exact (P2 CEIL_OFF sb so (or_intror (or_introl eq_refl)) Hl')
          | exact (P2 FLOOR_OFF sb so (or_intror (or_intror eq_refl)) Hl')].
      - intros i cb co Hi Hl'.
        rewrite LXz in Hl'; [| exact O1 | exact O2 | rewrite <- Z.add_assoc; apply ozx_k; ok_t].
        exact (P3 i cb co Hi Hl').
    Qed.

    Lemma hx_adown : ffw ge bm m -> a_down_real bm m' = a_down_real bm m.
    Proof.
      intros Hf. destruct (hx_facts Hf) as (_ & _ & _ & Ac).
      unfold a_down_real. hxm.
      destruct (Mem.load Mptr m bm 156) as [[] |] eqn:E; try reflexivity.
      destruct (Ac _ _ E) as (N1 & N2 & N3).
      rewrite LXz by (first [assumption | apply ozx_ne; exact N3]). reflexivity.
    Qed.

    Lemma hx_used : ffw ge bm m -> used_ok bm m -> used_ok bm m'.
    Proof.
      intros Hf U a La. hxm_in La. destruct (U a La) as (U1 & U2).
      destruct (hx_facts Hf) as (N1 & N2 & _).
      assert (K136 : Mem.load Mint32 m' bm MARIOOBJ_OFF = Mem.load Mint32 m bm MARIOOBJ_OFF) by (hxm; reflexivity).
      assert (Ap : forall ub uo, used_apart bm m ub uo -> used_apart bm m' ub uo).
      { intros ub uo A. split; [exact (proj1 A) |]. intros mb mo Hl. rewrite K136 in Hl. exact (proj2 A mb mo Hl). }
      (* a field of the used object, a whole Object away from Mario's *)
      assert (KU : forall uo ch k, used_apart bm m ob uo -> 0 <= k -> k + size_chunk ch <= 608 ->
                 Mem.load ch m' ob (Ptrofs.unsigned uo + k) = Mem.load ch m ob (Ptrofs.unsigned uo + k)).
      { intros uo ch k A K1 K2. apply LXz; [exact N1 | exact N2 |].
        destruct (proj2 A ob oo0 OBJ) as [E | E]; [exfalso; exact (E eq_refl) |].
        apply ozx_span; [unfold OBJ_SPAN in E; exact E | exact K1 | pose proof (size_chunk_pos ch); lia | exact K2]. }
      split.
      - intros Hp. destruct (U1 Hp) as (ub & uo & Lu & (base & top & Hin & Ht & P1 & P2 & P3) & A & (S & PP) & V).
        destruct (PP ob oo0 OBJ) as (Eu & p & Lp & Fp & Rp). subst ub.
        exists ob, uo. split; [hxm; exact Lu |].
        split; [| split; [exact (Ap _ _ A) | split]].
        + exists base, top. split; [exact Hin |]. split; [exact Ht |].
          rewrite !KU by (first [exact A | unfold O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF; cbn [size_chunk]; lia]).
          auto.
        + split; [exact S |]. intros mb mo Hl. rewrite K136, OBJ in Hl. injection Hl as <- <-.
          split; [reflexivity |]. exists p.
          rewrite LXz; [exact (conj Lp (conj Fp Rp)) | exact N1 | exact N2 |].
          apply ozx_k. ok_t.
        + intros w Lv. hxm_in Lv. exact (V w Lv).
      - intros Hcn. destruct (U2 Hcn) as (ub & uo & Lu & (y & Hin & P1) & A & (S & CP)).
        destruct (CP ob oo0 OBJ) as (Eu & CC). subst ub.
        exists ob, uo. split; [hxm; exact Lu |]. split; [| split; [exact (Ap _ _ A) |]].
        + exists y. split; [exact Hin |].
          rewrite KU by (first [exact A | unfold O_POSY, RAW_OFF; cbn [size_chunk]; lia]). exact P1.
        + split; [exact S |]. intros mb mo Hl. rewrite K136, OBJ in Hl. injection Hl as <- <-.
          split; [reflexivity |]. intros i cb co Hi Hl2.
          rewrite LXz in Hl2; [| exact N1 | exact N2 | rewrite <- Z.add_assoc; apply ozx_k; ok_t].
          exact (CC i cb co Hi Hl2).
    Qed.

    (* the animation world: the base over the regions and the changed
       globals (AnimWorld.anim_base_keep), the state's cells kept *)
    Lemma hx_anim_w : ffw ge bm m -> AnimWorld.anim_w ge bm m -> AnimWorld.anim_w ge bm m'.
    Proof.
      intros Hf AW. pose proof Hf as (Hgn & EX & FD).
      destruct (hx_facts Hf) as (O1 & O2 & _).
      ffw_unpack EX.
      assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      rewrite OBJ in Lo'. injection Lo' as E1 E2. subst bo oo.
      destruct AW as (ab' & bga & bauc & btab & otab & bt' & ot' & mb' & mo' & B & ST).
      pose proof B as (Sab & Sga & Sau & L0 & L8 & Lm & Sy & Q1 & Q2 & Q3 & Q4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
      assert (ab' = ab) by congruence. subst ab'.
      rewrite Lb in L8. injection L8 as <- <-.
      change 136 with MARIOOBJ_OFF in Lm. rewrite OBJ in Lm. injection Lm as <- <-.
      match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
      assert (NR : forall b z n, roff (rl ++ xgl) b z n -> b <> bm /\ ~ chg b /\ b <> ob).
      { intros b z n Hn. split; [| split].
        - intros ->. apply (wreg_off _ _ _ _ Hn). apply hx_app_l. exact (ffw_wregF_bm _ _ _ _ FWF).
        - intros [X | X].
          + apply (wreg_off _ _ _ _ Hn). apply hx_app_l. pose proof (xsym_ffw lp bm b m _ X FWF) as (R & _). ffw_simpl_in R. exact R.
          + apply (wreg_off _ _ _ _ Hn). apply hx_app_r. exact (xgl_wreg b X).
        - intros ->. apply (wreg_off _ _ _ _ Hn). apply hx_app_l. exact (ffw_wregF_bo _ _ _ _ FWF). }
      assert (Hperm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p)
        by (intros b ofs k p _ Hp; exact (PM b ofs k p Hp)).
      assert (Hld : keepR (rl ++ xgl) m m').
      { intros ch b z _ Nr. destruct (NR b _ _ Nr) as (A & Bc & C). exact (LXz ch b z A Bc (ozx_ne _ _ _ C)). }
      assert (W1 : Wff ge m gp SZ_SURFACE (rl ++ xgl)) by exact (Wff_xgl m gp rl W).
      assert (NT : forall id b, Genv.find_symbol ge id = Some b -> b <> btab)
        by (intros id b H; exact (proj1 (Sy id b H))).
      pose proof (AnimKeep.tab_roff ge bm m _ _ _ _ _ FWF B) as Ntab0. ffw_simpl_in Ntab0.
      assert (Ntab : roff (rl ++ xgl) btab (Ptrofs.unsigned otab) AnimData.TABSZ).
      { apply (proj2 (roff_app _ _ _ _ _ xgl_hd)). split; [exact Ntab0 |].
        apply roff_nblk. intros Hr1. destruct (rblk_xgl _ Hr1) as (id & _ & Hs). exact (NT id btab Hs eq_refl). }
      assert (Nga : ~ rblk (rl ++ xgl) bga).
      { pose proof (proj2 (Sy _ _ Sga)) as Gbt.
        intros Hr. destruct (hx_app_or _ _ _ Hr) as [Hr1 | Hr1].
        - revert Hr1.
          refine (ffw_rl_not_sym ge bm m _ _ bga FWF Sga ltac:(vm_compute; reflexivity) _ _ _);
            cbn [fw_bo fw_bt];
            first [ congruence | exact (AnimKeep.symne_ids ge _ _ _ _ Sga Hbm eq_refl)
                  | exact (not_eq_sym (AnimKeep.symne_ids ge _ _ _ _ Hbm Sga eq_refl)) ].
        - refine (xg_not_safe _ _ Sga _ _ (rblk_xgl _ Hr1)); vm_compute; reflexivity. }
      assert (Nab : ab <> bm) by exact (AnimKeep.symne_ids ge _ _ _ _ S5 Hbm eq_refl).
      assert (Cab : ~ chg ab) by (apply (nchg_safe _ _ S5); vm_compute; reflexivity).
      assert (Nabo : ab <> ob) by exact (proj1 (D4 ab ltac:(left; cbn; auto 10))).
      assert (KA : forall z, Mem.load Mint32 m' ab z = Mem.load Mint32 m ab z)
        by (intros z; exact (LXz Mint32 ab z Nab Cab (ozx_ne _ _ _ Nabo))).
      pose proof (AnimWorld.anim_base_keep ge bm m m' gp (rl ++ xgl) ab bga bauc btab otab bt ot ob oo0 B W1 Ntab Nga
                    NB Hperm Hld (LXm Mint32 136 ltac:(hsi)) (KA 0) (KA 8)
                    (LXm Mint32 144 ltac:(hsi)) (LXm Mint32 156 ltac:(hsi))) as B'.
      exists ab, bga, bauc, btab, otab, bt, ot, ob, oo0. split; [exact B' |].
      intros a La0 Ia. hxm_in La0. pose proof (ST a La0 Ia) as Sa.
      assert (Cbt : ~ chg bt).
      { intros [X | X].
        - pose proof (xsym_ffw lp bm bt m _ X FWF) as (_ & _ & N). ffw_simpl_in N. exact (N eq_refl).
        - exact (xg_dyn bt Dbt X). }
      apply (AnimWorld.anim_st_keep m m' ab bga bt ot ob oo0 Sa (KA 4)).
      - intros o ch Hin. apply LXz; [exact O1 | exact O2 |]. apply ozx_k.
        destruct Hin as [E | [E | [E | [E | []]]]]; injection E as <- <-; ok_t.
      - intros k rel ch v0 _ _. apply LXz; [exact D2 | exact Cbt | apply ozx_ne; exact D3].
    Qed.

    (* the audio state after the hole (the cap music's load_sequence keeps
       AudioInv: AudioInv.ls_frame_ai, HitboxFrame.hitbox_hh_ai) *)
    Hypothesis HAU : aud_w ge m'.

    (* the blocks lvl_w reads (its globals and the Camera, cam_w), off the
       audio blocks and the delayed-warp cells, are unchanged *)
    Lemma hx_rd_keep : ffw ge bm m -> AnimWorld.anim_w ge bm m -> lvl_w ge m ->
      forall b ch z, lw_blk ge m b \/ Genv.find_symbol ge mario._gMarioAnimsBuf = Some b ->
        ~ ablk ge aud_ls_ids b -> ~ ablk ge warp_ids b -> Mem.load ch m' b z = Mem.load ch m b z.
    Proof.
      intros Hf AW Hl.
      pose proof Hf as (_ & EX & _).
      ffw_unpack EX.
      intros b ch z Hb Na Nw.
      apply (LXz ch b z (AnimKeep.lvl_rd_ne_bm ge bm m b AW Hl Hb) (nchg_rd m b Hl Hb Na Nw)).
      apply ozx_ne.
      assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      rewrite OBJ in Lo'. injection Lo' as E1 E2. subst bo oo.
      exact (lvl_rd_not_sym ge m b _ _ Hl Hb (ff_Spool _ _ _ _ FWF) ltac:(vm_compute; reflexivity)).
    Qed.

    (* a hole that names no delayed-warp cell keeps warp_w *)
    Lemma hx_warp_nw : forallb (fun id => negb (existsb (Pos.eqb id) warp_ids)) XG = true ->
      ffw ge bm m -> AnimWorld.anim_w ge bm m -> lvl_w ge m -> warp_w ge m'.
    Proof.
      intros XN Hf AW Hl.
      assert (K : forall id b, Genv.find_symbol ge id = Some b -> In id lvl_ids -> forall ch z,
                    Mem.load ch m' b z = Mem.load ch m b z).
      { intros id b Hs Hin ch z.
        assert (Hb : lw_blk ge m b) by (left; exact (lvl_sym_of ge id b Hin Hs)).
        assert (Na : ~ ablk ge aud_ls_ids b) by exact (not_aud_sym ge id b Hs (lvl_ids_not_aud id Hin)).
        pose proof Hf as (_ & EX & _). ffw_unpack EX.
        assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
        rewrite OBJ in Lo'. injection Lo' as E1 E2. subst bo oo.
        apply (LXz ch b z (AnimKeep.lvl_rd_ne_bm ge bm m b AW Hl (or_introl Hb))).
        - intros [(id' & Hin' & Hs') | (id' & Hin' & Hs')].
          + exact (lvl_rd_not_sym ge m b id' b Hl (or_introl Hb) Hs' (xids_rd id' Hin') eq_refl).
          + assert (E : id' = id) by (eapply Genv.genv_vars_inj; [ exact Hs' | exact Hs ]). subst id'.
            pose proof (proj1 (forallb_forall _ _) XGok id Hin') as N. cbn beta in N.
            pose proof (proj1 (forallb_forall _ _) XN id Hin') as N2. cbn beta in N2.
            apply negb_true_iff in N2. rewrite N2, orb_false_r in N. apply negb_true_iff in N.
            assert (T : existsb (Pos.eqb id) safe_ids = true).
            { apply existsb_exists. exists id. split; [| apply Pos.eqb_refl].
              unfold safe_ids. apply in_or_app. right. apply in_or_app. left. exact Hin. }
            congruence.
        - apply ozx_ne.
          exact (lvl_rd_not_sym ge m b _ _ Hl (or_introl Hb) (ff_Spool _ _ _ _ FWF) ltac:(vm_compute; reflexivity)). }
      pose proof (proj1 (proj2 (proj2 Hl))) as (W1 & W2 & W3 & W4 & W5).
      split; [| split; [| split; [| split]]].
      - intros bp bw Hp Hw.
        rewrite (K _ bp Hp ltac:(unfold lvl_ids; cbn [In]; auto 20)), (K _ bw Hw ltac:(unfold lvl_ids; cbn [In]; auto 20)).
        exact (W1 bp bw Hp Hw).
      - intros b Hs. rewrite (K _ b Hs ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (W2 b Hs).
      - intros b Hs. rewrite (K _ b Hs ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (W3 b Hs).
      - intros bo bs Ho Hs.
        rewrite (K _ bo Ho ltac:(unfold lvl_ids; cbn [In]; auto 20)), (K _ bs Hs ltac:(unfold lvl_ids; cbn [In]; auto 20)).
        exact (W4 bo bs Ho Hs).
      - intros bo Ho. rewrite (K _ bo Ho ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (W5 bo Ho).
    Qed.

    (* the delayed-warp state after the hole (LtwFrame.ltw_warp_w for a
       death warp; hx_warp_nw when the hole names neither cell) *)
    Hypothesis HWW : warp_w ge m'.

    (* a hole that does not name sObjectCutscene keeps cut_w *)
    Lemma hx_cut_nw : existsb (Pos.eqb camera._sObjectCutscene) XG = false ->
      ffw ge bm m -> AnimWorld.anim_w ge bm m -> lvl_w ge m -> cut_w ge m'.
    Proof.
      intros XN Hf AW Hl. apply (cut_w_keep ge m m'); [| exact Hl]. intros b Hs.
      assert (Hb : lw_blk ge m b)
        by (right; left; exact (cam_sym_of ge camera._sObjectCutscene b ltac:(unfold cam_ids; cbn [In]; auto) Hs)).
      pose proof Hf as (_ & EX & _). ffw_unpack EX.
      assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      rewrite OBJ in Lo'. injection Lo' as E1 E2. subst bo oo.
      apply (LXz Mint8unsigned b 0 (AnimKeep.lvl_rd_ne_bm ge bm m b AW Hl (or_introl Hb))).
      - exact (nchg_id camera._sObjectCutscene b Hs ltac:(vm_compute; reflexivity) XN).
      - apply ozx_ne.
        exact (lvl_rd_not_sym ge m b _ _ Hl (or_introl Hb) (ff_Spool _ _ _ _ FWF) ltac:(vm_compute; reflexivity)).
    Qed.

    (* sObjectCutscene after the hole (hx_cut_nw when the hole does not name it) *)
    Hypothesis HCT : cut_w ge m'.

    Lemma hx_lvl : ffw ge bm m -> AnimWorld.anim_w ge bm m -> lvl_w ge m -> lvl_w ge m'.
    Proof.
      intros Hf AW Hl.
      pose proof (hx_rd_keep Hf AW Hl) as K.
      apply (lvl_w_unch_ww ge m m');
        [ intros b ch z Hb Na Nw; exact (K b ch z (or_introl Hb) Na Nw) | | exact HAU | exact HWW | exact HCT | exact Hl ].
      intros ab9 Sa z9 _. apply (K ab9 Mint32 z9 (or_intror Sa)).
      - exact (not_aud_sym ge _ ab9 Sa ltac:(vm_compute; reflexivity)).
      - exact (not_warp_sym ge _ ab9 Sa ltac:(vm_compute; reflexivity)).
    Qed.

    Theorem hx_fworld : fworld lp bm m -> fworld lp bm m'.
    Proof.
      intros (Ha & Hw & Hmo & Hd & Hf & Hu & Haw & Hl).
      split; [intros v Hl'; apply Ha; hxm_in Hl'; exact Hl' |].
      split; [exact (hx_world Hf Hw) |].
      split; [exact (hx_mobj Hf Hmo) |]. split; [rewrite (hx_adown Hf); exact Hd |].
      split; [exact (hx_ffw Hf) |]. split; [exact (hx_used Hf Hu) |].
      split; [exact (hx_anim_w Hf Haw) |]. exact (hx_lvl Hf Haw Hl).
    Qed.
  End HOLEX.
End HX.
