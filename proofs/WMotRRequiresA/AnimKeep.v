(* ====================================================================== *)
(* AnimKeep (GOAL 2): a call that keeps the frame world keeps the          *)
(* animation world (AnimWorld.anim_w) too.                                 *)
(*                                                                        *)
(* Every proved row rebuilds FfWorld.ffw after its call from              *)
(*   - the world fact Wff over ffw's region list ff_rl (Mario, his object, *)
(*     the DMA globals, the buffer, the camera globals...),               *)
(*   - the call changing memory only inside those blocks, keeping old      *)
(*     blocks and their permissions,                                       *)
(*   - the cells it must leave alone (FfKeepCheck.fk_same: marioObj,       *)
(*     the list's dmaTable and bufTarget...).                             *)
(* anim_w_keep turns the same facts into anim_w after the call: the table *)
(* and gMarioAnims are neither on ff_rl nor written; the animation state  *)
(* is either not needed (the action after is not a pole action after the *)
(* grab) or untouched.                                                    *)
(* ====================================================================== *)

From Coq Require Import ZArith List Bool Lia.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Clight.
From SM64.Generated Require mario game_init graph_node level_update surface_collision memory camera audio_external sound_init.
From SM64.Proofs.WMotRRequiresA Require Import AnimData AnimWorld FloorList FloorExec FfWorld.
From SM64.Proofs.WMotRRequiresA Require WMotRWorld.
Import ListNotations.
Local Open Scope Z_scope.

Section AK.
Variable ge : genv.
Variable bm : block.

(* the pole actions after the grab are used_ok's actions *)
Lemma not_used_not_anim : forall a, ~ In a WMotRWorld.used_acts -> ~ In a anim_acts.
Proof.
  intros a N H. apply N. cbn in H |- *.
  repeat (destruct H as [H | H]; [subst a; tauto |]). destruct H.
Qed.

Lemma symne_ids : forall id1 id2 b1 b2, Genv.find_symbol ge id1 = Some b1 ->
  Genv.find_symbol ge id2 = Some b2 -> Pos.eqb id1 id2 = false -> b1 <> b2.
Proof.
  intros id1 id2 b1 b2 H1 H2 N. apply Pos.eqb_neq in N.
  exact (Genv.global_addresses_distinct ge N H1 H2).
Qed.

(* the cells anim_st reads, unchanged *)
Definition anim_cells_kept (m m' : mem) (ab bo : block) (oo : ptrofs) (bt : block) (ot : ptrofs) : Prop :=
  Mem.load Mint32 m' ab 4 = Mem.load Mint32 m ab 4
  /\ (forall o ch, In (o, ch) [(56, Mint16signed); (60, Mint32); (64, Mint16signed); (72, Mint32)] ->
        Mem.load ch m' bo (Ptrofs.unsigned oo + o) = Mem.load ch m bo (Ptrofs.unsigned oo + o))
  /\ (forall k rel ch v, In k hs_ids -> In (rel, ch, v) (buf_cells k) ->
        Mem.load ch m' bt (Ptrofs.unsigned ot + rel) = Mem.load ch m bt (Ptrofs.unsigned ot + rel)).

(* the DMA table's bytes are off the walk's regions *)
Lemma tab_roff : forall m d bga bauc btab otab, ffw_facts ge bm m d ->
  anim_base ge bm m (fw_ab d) bga bauc btab otab (fw_bt d) (fw_ot d) (fw_bo d) (fw_oo d) ->
  roff (ff_rl_of bm d) btab (Ptrofs.unsigned otab) AnimData.TABSZ.
Proof.
  intros m d bga bauc btab otab F (Sab & Sga & Sau & L0 & L8 & Lm & Sy & D1 & D2 & D3 & D4 & D5
                   & _ & _ & _ & _ & _ & _ & _ & _ & Hbm).
  apply (ffw_roff_of ge bm m d btab _ _ F); [| congruence | exact D1 |].
  - intros ->. exact (proj1 (Sy _ _ Hbm) eq_refl).
  - intros id _ Hs. exact (proj1 (Sy _ _ Hs) eq_refl).
Qed.

Theorem anim_w_keep : forall m m' d,
  ffw_facts ge bm m d ->
  anim_w ge bm m ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p) ->
  keepR (ff_rl_of bm d) m m' ->
  Mem.load Mint32 m' bm 136 = Mem.load Mint32 m bm 136 ->
  Mem.load Mint32 m' (fw_ab d) 0 = Mem.load Mint32 m (fw_ab d) 0 ->
  Mem.load Mint32 m' (fw_ab d) 8 = Mem.load Mint32 m (fw_ab d) 8 ->
  Mem.load Mint32 m' bm 144 = Mem.load Mint32 m bm 144 ->
  Mem.load Mint32 m' bm 156 = Mem.load Mint32 m bm 156 ->
  ((forall a, Mem.load Mint32 m' bm 12 = Some (Vint a) -> ~ In (Int.unsigned a) anim_acts)
   \/ (Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12
       /\ anim_cells_kept m m' (fw_ab d) (fw_bo d) (fw_oo d) (fw_bt d) (fw_ot d))) ->
  anim_w ge bm m'.
Proof.
  intros m m' d F AW Hnb KP OFF K136 K0 K8 K144 K156 HK.
  pose proof (ff_S5 _ _ _ _ F) as S5. pose proof (ff_Lo _ _ _ _ F) as Lo.
  pose proof (ff_Lb _ _ _ _ F) as Lb. pose proof (ff_W _ _ _ _ F) as W.
  destruct AW as (ab' & bga & bauc & btab & otab & bt' & ot' & mb & mo & B & ST).
  pose proof B as (Sab & Sga & Sau & L0 & L8 & Lm & Sy & D1 & D2 & D3 & D4 & D5
                   & _ & _ & _ & _ & _ & _ & _ & _ & Hbm).
  assert (ab' = fw_ab d) by congruence. subst ab'.
  rewrite Lb in L8. injection L8 as <- <-.
  change FFW_OBJ with 136 in Lo. rewrite Lo in Lm. injection Lm as <- <-.
  assert (NT : forall id b, Genv.find_symbol ge id = Some b -> b <> btab)
    by (intros id b H; exact (proj1 (Sy id b H))).
  pose proof (tab_roff m d bga bauc btab otab F B) as Ntab.
  assert (Nga : ~ rblk (ff_rl_of bm d) bga).
  { pose proof (proj2 (Sy _ _ Sga)) as Gbt.
    apply (ffw_rl_not_sym ge bm m d _ bga F Sga); [reflexivity | | congruence | congruence].
    exact (symne_ids _ _ _ _ Sga Hbm eq_refl). }

  pose proof (anim_base_keep ge bm m m' (fw_gp d) _ (fw_ab d) bga bauc btab otab (fw_bt d) (fw_ot d)
                (fw_bo d) (fw_oo d) B W Ntab Nga Hnb KP OFF K136 K0 K8 K144 K156) as B'.
  exists (fw_ab d), bga, bauc, btab, otab, (fw_bt d), (fw_ot d), (fw_bo d), (fw_oo d). split; [exact B' |].
  intros a La Ia. destruct HK as [N | (K12 & K4 & Km & Kb)].
  - exfalso. exact (N a La Ia).
  - rewrite K12 in La.
    exact (anim_st_keep m m' (fw_ab d) bga (fw_bt d) (fw_ot d) (fw_bo d) (fw_oo d) (ST a La Ia) K4 Km Kb).
Qed.

(* THE TABLE AT A WALK'S START: gMarioAnimsBuf.dmaTable is a world object
   (off the walk's regions, the animation buffer's bytes among them), and
   holds the 209 entries (SmaXc.sma_uf) *)
Lemma anim_start : forall m d, ffw_facts ge bm m d -> anim_w ge bm m ->
  exists btab otab bga, Mem.load Mint32 m (fw_ab d) 0 = Some (Vptr btab otab)
    /\ wblk m (ff_rl_of bm d) (Vptr btab otab) AnimData.TABSZ
    /\ Genv.find_symbol ge game_init._gMarioAnims = Some bga /\ AnimData.tab_all m btab otab bga.
Proof.
  intros m d F (ab' & bga & bauc & btab & otab & bt' & ot' & mb & mo & B & _).
  pose proof (ff_S5 _ _ _ _ F) as S5. pose proof (ff_Lo _ _ _ _ F) as Lo. pose proof (ff_Lb _ _ _ _ F) as Lb.
  pose proof B as (Sab & Sga & Sau & L0 & L8 & Lm & Sy & D1 & D2 & D3 & D4 & D5
                   & Zt & _ & _ & _ & T & _ & _ & _ & Hbm).
  assert (ab' = fw_ab d) by congruence. subst ab'.
  rewrite Lb in L8. injection L8 as <- <-.
  change FFW_OBJ with 136 in Lo. rewrite Lo in Lm. injection Lm as <- <-.
  exists btab, otab, bga. split; [exact L0 |]. split; [| split; [exact Sga | exact T]].
  exists btab, otab. split; [reflexivity |]. split.
  - destruct T as (T1 & _). eapply Mem.valid_access_valid_block.
    eapply Mem.valid_access_implies; [eapply Mem.load_valid_access; exact T1 | constructor].
  - split; [vm_compute; discriminate |]. split; [exact Zt |].
    exact (tab_roff m d bga bauc btab otab F B).
Qed.

(* the two globals are not Mario's state block *)
Lemma lvl_ne_bm : forall m, anim_w ge bm m -> forall b, lvl_sym ge b -> b <> bm.
Proof.
  intros m AW b Hs.
  destruct AW as (ab' & bga & bauc & btab & otab & bt' & ot' & mb & mo & B & _).
  pose proof B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & Hbm).
  lvl_cases Hs; exact (symne_ids _ _ _ _ Hs Hbm eq_refl).
Qed.

(* the frame world's level cells (FfWorld.lvl_w) are globals' blocks off
   the walk's regions, so a walk's frame (unchanged outside the regions)
   keeps them *)
Theorem lvl_w_keep : forall m m' d,
  ffw_facts ge bm m d ->
  anim_w ge bm m ->
  Ple (Genv.genv_next ge) (Mem.nextblock m) ->
  keepR (ff_rl_of bm d) m m' ->
  (forall ab, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab ->
     Mem.load Mint32 m' ab 8 = Mem.load Mint32 m ab 8) ->
  lvl_w ge m -> lvl_w ge m'.
Proof.
  intros m m' d F AW Hgn OFF K8.
  pose proof AW as (ab' & bga & bauc & btab & otab & bt' & ot' & mb & mo & B & _).
  pose proof B as (Sab & _ & _ & _ & L8 & _ & Sy & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & Hbm).
  pose proof (ff_S5 _ _ _ _ F) as S5. pose proof (ff_Lb _ _ _ _ F) as Lb.
  assert (ab' = fw_ab d) by congruence. subst ab'.
  rewrite Lb in L8. injection L8 as <- <-.
  exact (lvl_w_keep_rl ge bm m m' d F (lvl_ne_bm m AW) Hbm (fun id b H => proj2 (Sy id b H)) Hgn OFF (K8 _ S5)).
Qed.

(* the blocks lvl_w reads are not Mario's state block *)
Lemma lvl_rd_ne_bm : forall m b, anim_w ge bm m -> lvl_w ge m ->
  lw_blk ge m b \/ Genv.find_symbol ge mario._gMarioAnimsBuf = Some b -> b <> bm.
Proof.
  intros m b AW LW Hb.
  destruct AW as (ab' & bga & bauc & btab & otab & bt' & ot' & mb & mo & B & _).
  pose proof B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & Hbm).
  exact (lvl_rd_not_sym ge m b _ bm LW Hb Hbm ltac:(vm_compute; reflexivity)).
Qed.

(* ... and any change that leaves the blocks lvl_w reads alone *)
Lemma lvl_w_keep_ne : forall m m' (P : block -> Prop),
  (forall b, lw_blk ge m b \/ Genv.find_symbol ge mario._gMarioAnimsBuf = Some b -> P b) ->
  (forall ch b z, P b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  lvl_w ge m -> lvl_w ge m'.
Proof.
  intros m m' P HP HL. apply lvl_w_unch.
  - intros b ch z Hs. exact (HL ch b z (HP b (or_introl Hs))).
  - intros ab Sa. exact (HL Mint32 ab 8 (HP ab (or_intror Sa))).
Qed.


End AK.

(* ---- the regions without the animation buffer ----
   Code that starts no DMA (the geometry and wall calls, GeoCalls) keeps
   whole blocks: over the regions other than the buffer, each a block of its
   own, the world fact is the block form. *)
Definition WffB (ge : genv) (m : mem) (gp : meminj) (rl : list (option val)) : Prop :=
  allptr rl /\ Wff ge m gp SZ_SURFACE rl.

Definition ff_rlB (bm : block) (d : ffw_wit) : list (option val) :=
  map Some [Vptr bm Ptrofs.zero; Vptr (fw_bo d) (fw_oo d); Vptr (fw_bfi d) Ptrofs.zero;
            Vptr (fw_bmiss d) Ptrofs.zero; Vptr (fw_bcalls d) Ptrofs.zero; Vptr (fw_ab d) Ptrofs.zero;
            Vptr (fw_biom d) Ptrofs.zero; Vptr (fw_bmq d) Ptrofs.zero; Vptr (fw_brm d) Ptrofs.zero;
            Vptr (fw_blk d) Ptrofs.zero; Vptr (fw_bpc d) Ptrofs.zero; Vptr (fw_bsr d) Ptrofs.zero;
            Vptr (fw_bsrc d) Ptrofs.zero; Vptr (fw_bsms d) Ptrofs.zero; Vptr (fw_bbs d) Ptrofs.zero;
            Vptr (fw_bfa d) Ptrofs.zero].

Lemma ff_rlB_ptr : forall bm d, allptr (ff_rlB bm d).
Proof.
  intros bm d v Hin. unfold ff_rlB in Hin. cbn [map In] in Hin.
  repeat (destruct Hin as [<- | Hin]; [eexists; eexists; reflexivity |]). destruct Hin.
Qed.

Lemma ff_rlB_rregs : forall bm d x, In x (rregs (ff_rlB bm d)) -> In x (rregs (ff_rl_of bm d)).
Proof.
  intros bm d x Hin. rewrite ffw_rregs. cbn [ff_rlB map rregs In] in Hin |- *.
  repeat (destruct Hin as [<- | Hin]; [auto 25 |]). destruct Hin.
Qed.

Lemma ff_rlB_blk : forall bm d b, rblk (ff_rl_of bm d) b -> b <> fw_bt d -> rblk (ff_rlB bm d) b.
Proof.
  intros bm d b H N. destruct (ffw_wreg bm d b H N) as (o & Hin). rewrite ffw_rregs in Hin. cbn [In] in Hin.
  exists o. unfold ff_rlB. cbn [map In].
  repeat (destruct Hin as [E | Hin]; [first [discriminate E | injection E as <- <-; auto 25] |]). destruct Hin.
Qed.

Lemma ff_rlB_bm : forall bm d, rblk (ff_rlB bm d) bm.
Proof. intros bm d. exists Ptrofs.zero. left. reflexivity. Qed.

(* a region global's block is among them *)
Lemma ff_rlB_sym : forall ge bm m d id b, ffw_facts ge bm m d -> In id ffw_reg_ids ->
  Genv.find_symbol ge id = Some b -> rblk (ff_rlB bm d) b.
Proof.
  intros ge bm m d id b F Hr Hs.
  exact (ff_rlB_blk bm d b (ffw_rl_sym ge bm m d id b F Hr Hs) (proj2 (ffw_reg_apart ge bm m d id b F Hr Hs))).
Qed.

Lemma WffB_of : forall ge bm m gp d, Wff ge m gp SZ_SURFACE (ff_rl_of bm d) -> WffB ge m gp (ff_rlB bm d).
Proof.
  intros ge bm m gp d W. split; [apply ff_rlB_ptr |]. revert W. apply Wff_mono.
  - intros b H. destruct (allptr_wreg _ b (ff_rlB_ptr bm d) H) as (o & Hin).
    exists o. exact (regs_in _ _ _ _ (ff_rlB_rregs bm d _ Hin)).
  - intros b z n H b' o s Hin. exact (H b' o s (ff_rlB_rregs bm d _ Hin)).
Qed.
