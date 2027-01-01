(* ======================================================================= *)
(* HoleC (GOAL 2, 2026-12-25): HoleX for set_camera_mode.  The changed     *)
(* memory is a list XG of globals no world fact reads, and the first 48    *)
(* bytes of the area's Camera (a main-pool allocation, not a global).      *)
(*                                                                         *)
(* The Camera is one more region of the world fact, kept off the listed    *)
(* surfaces and nodes, m->floor and the animation table and buffer by      *)
(* cam_w and PoolData.pool_w; its cutscene byte (48) is past the change.   *)
(* Mario's state and his object are untouched, so unlike HoleX there is no *)
(* window to thread.                                                       *)
(*   hc_keep   fworld and pool_w after, from both before                   *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require mario level_update object_list_processor area game_init camera surface_load.
From SM64.Proofs Require Import AGates SymbolicLinking RealFrameValue RealFrameLinked.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec RegRange FfWorld.
From SM64.Proofs.WMotRRequiresA Require Import AnimData.
From SM64.Proofs.WMotRRequiresA Require HoleX AnimWorld AnimKeep.
From SM64.Proofs.WMotRRequiresA Require Import PoolData PoolFrame.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
Import ListNotations.
Local Open Scope Z_scope.

(* every global a world fact reads *)
Definition rd_ids : list ident := HoleX.safe_ids ++ aud_ls_ids ++ MarioFoot.mf_ids ++ [MarioFoot.TSS].
Definition xg_strict (XG : list ident) : bool := forallb (fun id => negb (existsb (Pos.eqb id) rd_ids)) XG.

Lemma in_rd : forall id, In id rd_ids -> existsb (Pos.eqb id) rd_ids = true.
Proof. intros id H. apply existsb_exists. exists id. split; [exact H | apply Pos.eqb_refl]. Qed.
Lemma rd_lvl : forall id, In id lvl_ids -> In id rd_ids.
Proof. intros id H. unfold rd_ids, HoleX.safe_ids. rewrite !in_app_iff. tauto. Qed.
Lemma rd_cam : forall id, In id cam_ids -> In id rd_ids.
Proof. intros id H. unfold rd_ids, HoleX.safe_ids. rewrite !in_app_iff. tauto. Qed.
Lemma rd_aud : forall id, In id aud_ls_ids -> In id rd_ids.
Proof. intros id H. unfold rd_ids. rewrite !in_app_iff. tauto. Qed.
Lemma rd_mf : forall id, In id MarioFoot.mf_ids -> In id rd_ids.
Proof. intros id H. unfold rd_ids. rewrite !in_app_iff. tauto. Qed.

Section HC.
  Variable lp : Clight.program.
  Variable bm : block.
  Notation ge := (lp_ge lp).
  Variable XG : list ident.
  Hypothesis XGs : xg_strict XG = true.

  Lemma hc_XGok : forallb (fun id => negb (existsb (Pos.eqb id) HoleX.safe_ids)
                                    || existsb (Pos.eqb id) HoleX.warp_ids) XG = true.
  Proof.
    apply forallb_forall. intros id Hin. pose proof (proj1 (forallb_forall _ _) XGs id Hin) as N. cbv beta in N.
    unfold rd_ids in N. rewrite existsb_app, negb_orb in N. apply andb_prop in N as [N _]. exact (orb_true_intro _ _ (or_introl N)).
  Qed.

  Lemma rd_not_xg : forall id b, Genv.find_symbol ge id = Some b -> existsb (Pos.eqb id) rd_ids = true -> ~ HoleX.xg lp XG b.
  Proof.
    intros id b Hs T (id' & Hin & Hs').
    assert (E : id' = id) by (eapply Genv.genv_vars_inj; [exact Hs' | exact Hs]). subst id'.
    pose proof (proj1 (forallb_forall _ _) XGs id Hin) as N. cbv beta in N. rewrite T in N. discriminate N.
  Qed.

  Variables (m m' : mem) (cb : block) (co : ptrofs).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis CMB : cam_cb ge m cb co.
  Hypothesis PW : pool_w ge bm m.
  Hypothesis NB : Ple (Mem.nextblock m) (Mem.nextblock m').
  Hypothesis PM : forall b o k p, Mem.perm m b o k p -> Mem.perm m' b o k p.
  Hypothesis LD : forall ch b z, ~ HoleX.xg lp XG b ->
    (b <> cb \/ z + size_chunk ch <= Ptrofs.unsigned co \/ Ptrofs.unsigned co + 48 <= z) ->
    Mem.load ch m' b z = Mem.load ch m b z.
  Hypothesis CLK : forall gp, closed_by gp m -> syms_mapped ge gp -> gp bm <> None ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m' /\ syms_mapped ge gp'.

  Section W.
    Hypothesis CW : cam_w ge m.

    Lemma hc_cam : Ple (Genv.genv_next ge) cb /\ Ptrofs.unsigned co + CAM_SZ <= Ptrofs.max_unsigned
      /\ (forall ab bt ot, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab ->
            Mem.load Mint32 m ab 8 = Some (Vptr bt ot) -> bt <> cb \/ Ptrofs.unsigned ot + BUFSZ <= Ptrofs.unsigned co
              \/ Ptrofs.unsigned co + CAM_SZ <= Ptrofs.unsigned ot)
      /\ cam_tb ge m cb co
      /\ forall hd, part_head ge m hd ->
          (forall b os, on_list m hd (Vptr b os) -> roff (cam_rg cb co) b (Ptrofs.unsigned os) 48)
          /\ (hd <> Vint Int.zero -> wf_off m (cam_rg cb co) hd).
    Proof.
      destruct CMB as (ga & bad & o & Sg & Lg & Lc).
      destruct (cam_w_cb ge m CW ga bad o Sg Lg) as (cb1 & co1 & L1 & Pg & Ab & _ & Sz & _).
      rewrite Lc in L1. injection L1 as <- <-.
      destruct (cam_w_tb ge m CW ga bad o Sg Lg) as (cb1 & co1 & L1 & TB). rewrite Lc in L1. injection L1 as <- <-.
      destruct (pool_off_cam ge m CW (proj1 PW) ga bad o Sg Lg) as (cb1 & co1 & L1 & D).
      rewrite Lc in L1. injection L1 as <- <-. auto 6.
    Qed.

    Lemma hc_floor : forall sb s, Mem.load Mint32 m bm FFW_FLOOR = Some (Vptr sb s) ->
      roff (cam_rg cb co) sb (Ptrofs.unsigned s) 48.
    Proof.
      destruct CMB as (ga & bad & o & Sg & Lg & Lc).
      pose proof (proj2 (proj2 PW) ga Sg) as AC. rewrite Lg in AC.
      destruct (floor_off_cam ge bm m CW PW bad o AC ltac:(congruence)) as (cb1 & co1 & L1 & D).
      rewrite Lc in L1. injection L1 as <- <-. exact D.
    Qed.

    Lemma cam_ne : forall id b, Genv.find_symbol ge id = Some b -> b <> cb.
    Proof.
      intros id b Hs ->. pose proof (Genv.genv_symb_range _ _ Hs) as R. pose proof (proj1 hc_cam) as P.
      exact (Plt_strict _ (Plt_Ple_trans _ _ _ R P)).
    Qed.

    (* a global a world fact reads is unchanged *)
    Lemma LG : forall id b, Genv.find_symbol ge id = Some b -> existsb (Pos.eqb id) rd_ids = true ->
      forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
    Proof. intros id b Hs T ch z. exact (LD ch b z (rd_not_xg id b Hs T) (or_introl (cam_ne id b Hs))). Qed.
    Lemma LM : forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z.
    Proof. exact (LG _ bm Hbm ltac:(vm_compute; reflexivity)). Qed.

    Lemma cam_rng : forall b z n, roff (cam_rg cb co) b z n ->
      b <> cb \/ z + n <= Ptrofs.unsigned co \/ Ptrofs.unsigned co + 48 <= z.
    Proof.
      intros b z n H. apply roff_rng1 in H; [| vm_compute; split; discriminate].
      unfold CAM_SZ in H. destruct H as [H | [H | H]]; [left; congruence | right; right; lia | right; left; exact H].
    Qed.

    Lemma cam_hd : hd_ptr (cam_rg cb co).
    Proof. exact I. Qed.

    (* the regions: the walk's, the globals, the Camera *)
    Definition rgs (rl : list (option val)) := (rl ++ HoleX.xgl lp XG) ++ cam_rg cb co.
    Lemma rgs_split : forall rl b z n, roff (rgs rl) b z n ->
      roff rl b z n /\ ~ HoleX.xg lp XG b /\ roff (cam_rg cb co) b z n.
    Proof.
      intros rl b z n H. apply (proj1 (roff_app _ _ _ _ _ cam_hd)) in H as [H C].
      apply (proj1 (roff_app _ _ _ _ _ (HoleX.xgl_hd lp XG))) in H as [R X].
      split; [exact R | split; [| exact C]]. intros Y. exact (wreg_off _ _ _ _ X (HoleX.xgl_wreg lp XG b Y)).
    Qed.
    Lemma rgs_keep : forall rl, keepR (rgs rl) m m'.
    Proof. intros rl ch b z _ R. destruct (rgs_split _ _ _ _ R) as (_ & X & C). exact (LD ch b z X (cam_rng _ _ _ C)). Qed.
    Lemma rgs_Wff : forall gp rl, Wff ge m gp SZ_SURFACE rl -> Wff ge m gp SZ_SURFACE (rgs rl).
    Proof.
      intros gp rl W. unfold rgs. apply AnimWorld.Wff_ext; [exact cam_hd | | | exact (HoleX.Wff_xgl lp XG hc_XGok m gp rl W)].
      - intros id bp _ Hs (o & [E | [E | []]]); [| discriminate E]. injection E as E _. exact (cam_ne id bp Hs (eq_sym E)).
      - intros hd Hh. destruct (proj2 (proj2 (proj2 (proj2 hc_cam))) hd Hh) as (A & B). split; [| exact A].
        destruct (Val.eq hd (Vint Int.zero)) as [-> | N]; [constructor | exact (B N)].
    Qed.
    Lemma hc_perm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p.
    Proof. intros b ofs k p _. exact (PM b ofs k p). Qed.

    (* Mario's object *)
    Lemma LO : forall bo, Genv.find_symbol ge object_list_processor._gObjectPool = Some bo ->
      forall ch z, Mem.load ch m' bo z = Mem.load ch m bo z.
    Proof. intros bo Hs. exact (LG _ bo Hs ltac:(vm_compute; reflexivity)). Qed.

    Lemma hc_ffw : ffw ge bm m -> ffw ge bm m'.
    Proof.
      intros Hf. pose proof Hf as (Hgn & EX & FD). ffw_unpack EX.
      match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
      pose proof (rgs_Wff gp rl W) as W1.
      destruct (CLK gp HC HS HM) as (gp' & Hinc & HC' & HS').
      pose proof (Wff_keep2 ge m m' (rgs rl) NB hc_perm (rgs_keep rl) gp gp' Hinc W1) as W2.
      pose proof (LO bo Spool) as KO.
      assert (KA : forall ch z, Mem.load ch m' ab z = Mem.load ch m ab z) by exact (LG _ ab S5 ltac:(vm_compute; reflexivity)).
      assert (WK : wptr_kept ge m m').
      { intros id b Hin Hs. unfold wptr_ids in Hin. cbn [In] in Hin.
        repeat (destruct Hin as [<- | Hin]; [exact (LG _ b Hs ltac:(vm_compute; reflexivity) Mint32 0) |]). destruct Hin. }
      apply (ffw_rebuild ge bm m m' _ gp' FWF (Ple_trans _ _ _ Hgn NB) NB Hinc HC' WK).
      - apply (AnimWorld.Wff_app_l ge m' gp' SZ_SURFACE rl (HoleX.xgl lp XG) (HoleX.xgl_hd lp XG)).
        exact (AnimWorld.Wff_app_l ge m' gp' SZ_SURFACE _ (cam_rg cb co) cam_hd W2).
      - exact (floor_data_keep2 ge m m' (rgs rl) NB hc_perm (rgs_keep rl) gp W1 WK FD).
      - intros ch b z Hr. ffw_read_split Hr; first [apply LM | apply KA | apply KO].
      - apply (ffw_surf_ok_kept ge bm m m' _ FWF). intros z ch _. apply LM.
    Qed.

    Lemma hc_pool : ffw ge bm m -> pool_w ge bm m'.
    Proof.
      intros (_ & EX & _). ffw_unpack EX. destruct PW as (PD & FS & AC).
      pose proof (rgs_Wff gp _ W) as W1.
      assert (KP : forall id b, In id pool_ids -> Genv.find_symbol ge id = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0).
      { intros id b Hin Hs. apply (LG id b Hs), in_rd, rd_cam. unfold cam_ids. cbn [In].
        destruct Hin as [<- | [<- | []]]; auto. }
      split; [exact (pool_data_keep2 ge m m' _ gp SZ_SURFACE (rgs_keep _) W1 KP PD) |]. split.
      - apply (floor_slot_back ge bm m m' PD); [intros b Hs; exact (KP _ b (or_introl eq_refl) Hs) | | exact FS].
        intros sb s L. left. rewrite LM in L. exact L.
      - apply (area_cur_keep ge bm m m'); [| apply LM | exact AC].
        intros b Hs. exact (LG _ b Hs ltac:(vm_compute; reflexivity) Mint32 0).
    Qed.

    Lemma coll_same : forall v, (forall b o, v = Vptr b o -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
      coll_obj_ok m v -> coll_obj_ok m' v.
    Proof.
      intros v K (b & o & t & E & Lt & Hin & Hp & Hc). pose proof (K b o E) as Kb.
      exists b, o, t. split; [exact E |]. split; [rewrite Kb; exact Lt |]. split; [exact Hin |]. split; intros Ht.
      - destruct (Hp Ht) as (base & top & Hi & P1 & P2 & P3). exists base, top. rewrite !Kb. auto.
      - destruct (Hc Ht) as (y & Hi & P1). exists y. rewrite Kb. auto.
    Qed.

    Lemma hc_world : ffw ge bm m -> wmotr_world bm m -> wmotr_world bm m'.
    Proof.
      intros (_ & EX & _) (Hw & Hc & Hfl & Hh & Hr & Hq & Ho). ffw_unpack EX. pose proof (LO bo Spool) as KO.
      split; [exact I |]. split; [exact I |]. split; [| rewrite !LM; split; [exact Hh | split; [exact Hr | split; [exact Hq |]]]].
      - intros v Hl. rewrite LM in Hl. destruct (Hfl v Hl) as [Hn0 | (b & o & t & -> & Lt & Hin)]; [left; exact Hn0 | right].
        exists b, o, t. split; [reflexivity |]. split; [| exact Hin]. rewrite <- Lt. apply LD.
        + exact (HoleX.xg_dyn lp XG b (Spl b o Hl)).
        + pose proof (cam_rng _ _ _ (hc_floor b o Hl)) as [N | N]; [left; exact N | right].
          cbn [size_chunk]. destruct N; [left; lia | right; assumption].
      - destruct Ho as (mb & mo & s & n & Hl & Ls & Hs & Ln & Hn & Hall).
        assert (E : mb = bo) by (change MARIOOBJ_OFF with FFW_OBJ in Hl; congruence). subst mb.
        exists bo, mo, s, n. rewrite LM, !KO.
        split; [exact Hl | split; [exact Ls | split; [exact Hs | split; [exact Ln | split; [exact Hn |]]]]].
        intros i v Hi Hl2. rewrite KO in Hl2. pose proof (Hall i v Hi Hl2) as Hok.
        apply coll_same; [| exact Hok]. intros cb0 co0 ->.
        assert (mo = oo) by (change MARIOOBJ_OFF with FFW_OBJ in Hl; congruence). subst mo.
        change COLL_OFF with FFW_COLL in Hl2. rewrite (Co i cb0 co0 ltac:(lia) Hl2). exact KO.
    Qed.

    Lemma hc_mobj : ffw ge bm m -> mobj_apart bm m -> mobj_apart bm m'.
    Proof.
      intros (_ & EX & _) Hmo mb mo Hl. ffw_unpack EX. pose proof (LO bo Spool) as KO.
      rewrite LM in Hl. assert (mb = bo) by (change MARIOOBJ_OFF with FFW_OBJ in Hl; congruence). subst mb.
      destruct (Hmo bo mo Hl) as (P1 & P2 & P3). split; [exact P1 |]. split.
      - intros off sb so Hoff Hl'. rewrite LM in Hl'. exact (P2 off sb so Hoff Hl').
      - intros i b o Hi Hl'. rewrite KO in Hl'. exact (P3 i b o Hi Hl').
    Qed.

    Lemma hc_adown : ffw ge bm m -> a_down_real bm m' = a_down_real bm m.
    Proof.
      intros (_ & EX & _). ffw_unpack EX. unfold a_down_real. rewrite LM.
      destruct (Mem.load Mptr m bm 156) as [[| | | | | bc oc] |] eqn:E; try reflexivity.
      assert (E' : Mem.load Mint32 m bm FFW_CTL = Some (Vptr bc oc)) by exact E. rewrite Lc in E'. injection E' as ->.
      rewrite (LG _ bc (Sctl bc oc eq_refl) ltac:(vm_compute; reflexivity)). reflexivity.
    Qed.

    Lemma hc_used : ffw ge bm m -> used_ok bm m -> used_ok bm m'.
    Proof.
      intros (_ & EX & _) U a La0. ffw_unpack EX. pose proof (LO bo Spool) as KO. rewrite LM in La0.
      assert (Ob : forall mb mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) -> mb = bo)
        by (intros mb mo Hl; change MARIOOBJ_OFF with FFW_OBJ in Hl; congruence).
      assert (Ap : forall ub uo, used_apart bm m ub uo -> used_apart bm m' ub uo).
      { intros ub uo A. split; [exact (proj1 A) |]. intros mb mo Hl. rewrite LM in Hl. exact (proj2 A mb mo Hl). }
      assert (OBJ : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      destruct (U a La0) as (U1 & U2). split.
      - intros Hp. destruct (U1 Hp) as (ub & uo & Lu & (base & top & Hin & Ht & P1 & P2 & P3) & A & (S & PP) & V).
        destruct (PP bo oo OBJ) as (Eu & p & Lp & Fp & Rp). subst ub.
        exists bo, uo. split; [rewrite LM; exact Lu |]. split; [| split; [exact (Ap _ _ A) | split]].
        + exists base, top. rewrite !KO. auto 6.
        + split; [exact S |]. intros mb mo Hl. rewrite LM, OBJ in Hl. injection Hl as <- <-.
          split; [reflexivity |]. exists p. rewrite KO. exact (conj Lp (conj Fp Rp)).
        + intros w Lv. rewrite LM in Lv. exact (V w Lv).
      - intros Hcn. destruct (U2 Hcn) as (ub & uo & Lu & (y & Hin & P1) & A & (S & CP)).
        destruct (CP bo oo OBJ) as (Eu & CC). subst ub.
        exists bo, uo. split; [rewrite LM; exact Lu |]. split; [| split; [exact (Ap _ _ A) |]].
        + exists y. rewrite KO. exact (conj Hin P1).
        + split; [exact S |]. intros mb mo Hl. rewrite LM, OBJ in Hl. injection Hl as <- <-.
          split; [reflexivity |]. intros i b o Hi Hl2. rewrite KO in Hl2. exact (CC i b o Hi Hl2).
    Qed.

    Lemma bufc_fit : forall k rel ch v, In k hs_ids -> In (rel, ch, v) (AnimWorld.buf_cells k) ->
      0 <= rel /\ rel + size_chunk ch <= BUFSZ.
    Proof.
      assert (A : forallb (fun k => forallb (fun x => let '(rel, ch, _) := x in
                    (0 <=? rel) && (rel + size_chunk ch <=? BUFSZ)) (AnimWorld.buf_cells k)) hs_ids = true)
        by (vm_compute; reflexivity).
      intros k rel ch v Hk Hin.
      pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) A k Hk) _ Hin) as B. cbn beta iota in B.
      apply andb_prop in B as [B1 B2]. apply Z.leb_le in B1. apply Z.leb_le in B2. exact (conj B1 B2).
    Qed.

    Lemma hc_anim : ffw ge bm m -> AnimWorld.anim_w ge bm m -> AnimWorld.anim_w ge bm m'.
    Proof.
      intros (_ & EX & _) AW. ffw_unpack EX. pose proof (LO bo Spool) as KO.
      destruct AW as (ab' & bga & bauc & btab & otab & bt' & ot' & mb' & mo' & B & ST).
      pose proof B as (Sab & Sga & Sau & L0 & L8 & Lm & Sy & _).
      assert (ab' = ab) by congruence. subst ab'. rewrite Lb in L8. injection L8 as <- <-.
      change 136 with FFW_OBJ in Lm. rewrite Lo in Lm. injection Lm as <- <-.
      destruct hc_cam as (Pcb & Mx & Bf & Tb & _).
      pose proof (AnimKeep.tab_roff ge bm m _ _ _ _ _ FWF B) as Ntab0. ffw_simpl_in Ntab0.
      match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
      assert (Ntab : roff (rgs rl) btab (Ptrofs.unsigned otab) AnimData.TABSZ).
      { apply (proj2 (roff_app _ _ _ _ _ cam_hd)). split.
        - apply (proj2 (roff_app _ _ _ _ _ (HoleX.xgl_hd lp XG))). split; [exact Ntab0 |].
          apply roff_nblk. intros Hr1. destruct (HoleX.rblk_xgl lp XG _ Hr1) as (id & _ & Hs). exact (proj1 (Sy id btab Hs) eq_refl).
        - apply roff_rng1; [vm_compute; split; discriminate |].
          destruct (Tb ab btab otab S5 L0) as [N | [N | N]]; [left; congruence | right; right; exact N | right; left; exact N]. }
      assert (Nga : ~ rblk (rgs rl) bga).
      { intros Hr. destruct (HoleX.hx_app_or _ _ _ Hr) as [Hr0 | (o & [E | [E | []]])];
          [| injection E as E _; exact (cam_ne _ _ Sga (eq_sym E)) | discriminate E].
        destruct (HoleX.hx_app_or _ _ _ Hr0) as [Hr1 | Hr1].
        - pose proof (proj2 (Sy _ _ Sga)) as Gbt. revert Hr1.
          refine (ffw_rl_not_sym ge bm m _ _ bga FWF Sga ltac:(vm_compute; reflexivity) _ _ _);
            cbn [fw_bo fw_bt];
            first [ congruence | exact (AnimKeep.symne_ids ge _ _ _ _ Sga Hbm eq_refl)
                  | exact (not_eq_sym (AnimKeep.symne_ids ge _ _ _ _ Hbm Sga eq_refl))
                  | exact (AnimKeep.symne_ids ge _ _ _ _ Sga Spool eq_refl) ].
        - exact (rd_not_xg _ _ Sga ltac:(vm_compute; reflexivity) (HoleX.rblk_xgl lp XG _ Hr1)). }
      assert (KA : forall ch z, Mem.load ch m' ab z = Mem.load ch m ab z) by exact (LG _ ab S5 ltac:(vm_compute; reflexivity)).
      pose proof (AnimWorld.anim_base_keep ge bm m m' gp (rgs rl) ab bga bauc btab otab bt ot bo oo B (rgs_Wff gp rl W) Ntab Nga
                    NB hc_perm (rgs_keep rl) (LM Mint32 136) (KA Mint32 0) (KA Mint32 8) (LM Mint32 144) (LM Mint32 156)) as B'.
      exists ab, bga, bauc, btab, otab, bt, ot, bo, oo. split; [exact B' |].
      intros a La0 Ia. rewrite LM in La0.
      apply (AnimWorld.anim_st_keep m m' ab bga bt ot bo oo (ST a La0 Ia) (KA Mint32 4)).
      - intros o ch _. apply KO.
      - intros k rel ch v0 Hk Hin. destruct (bufc_fit k rel ch v0 Hk Hin) as (R1 & R2).
        apply LD; [exact (HoleX.xg_dyn lp XG bt Dbt) |].
        destruct (Bf ab bt ot S5 Lb) as [N | [N | N]]; [left; exact N | right; left; lia | right; right].
        unfold CAM_SZ in N. lia.
    Qed.
  End W.

  Lemma hc_lvl : lvl_w ge m -> lvl_w ge m'.
  Proof.
    intros Hl. pose proof (lvl_w_cam ge m Hl) as CW. apply (lvl_w_unch_c ge m m').
    - intros b ch z [Hb | (id & Hin & Hs)] _.
      + destruct (lvl_sym_ids ge b Hb) as (id & Hin & Hs). exact (LG CW id b Hs (in_rd _ (rd_lvl _ Hin)) ch z).
      + exact (LG CW id b Hs (in_rd _ (rd_cam _ Hin)) ch z).
    - intros cb1 co1 (ga & bad & o & Sg & Lg & Lc). destruct CMB as (ga1 & bad1 & o1 & Sg1 & Lg1 & Lc1).
      rewrite Sg in Sg1. injection Sg1 as <-. rewrite Lg in Lg1. injection Lg1 as <- <-. rewrite Lc in Lc1. injection Lc1 as -> ->.
      apply LD; [exact (HoleX.xg_dyn lp XG cb (proj1 (hc_cam CW))) | right; right; lia].
    - intros ab Sa z _. exact (LG CW _ ab Sa ltac:(vm_compute; reflexivity) Mint32 z).
    - apply (aud_w_unch ge m m'); [| exact (lvl_w_aud ge m Hl)].
      intros b ch z (id & Hin & Hs). exact (LG CW id b Hs (in_rd _ (rd_aud _ Hin)) ch z).
    - exact Hl.
  Qed.

  (* THE RESULT *)
  Theorem hc_keep : MarioFoot.flg_ok ge m m' -> fworld lp bm m ->
    fworld lp bm m' /\ pool_w ge bm m'
    /\ (forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z)
    /\ (forall c, read_cells bm m c -> read_cells bm m' c)
    /\ (fresh bm m -> fresh bm m')
    /\ MarioFoot.MFt ge bm m m'.
  Proof.
    intros FG (Ha & Hw & Hmo & Hd & Hf & Hu & Haw & Hl). pose proof (lvl_w_cam ge m Hl) as CW. pose proof (LM CW) as KM.
    split; [| split; [exact (hc_pool CW Hf) | split; [exact KM | split; [| split]]]].
    - split; [intros v Hl'; apply Ha; rewrite KM in Hl'; exact Hl' |].
      split; [exact (hc_world CW Hf Hw) |]. split; [exact (hc_mobj CW Hf Hmo) |].
      split; [rewrite (hc_adown CW Hf); exact Hd |]. split; [exact (hc_ffw CW Hf) |].
      split; [exact (hc_used CW Hf Hu) |]. split; [exact (hc_anim CW Hf Haw) | exact (hc_lvl Hl)].
    - intros c (H1 & H2 & H3 & H4 & H5 & H6 & bo & oo & H7 & H8). pose proof Hf as (_ & (d & F) & _).
      assert (E : bo = fw_bo d) by (assert (Y : Mem.load Mint32 m bm FFW_OBJ = Some (Vptr bo oo)) by exact H7; pose proof (ff_Lo _ _ _ _ F) as X; congruence).
      unfold read_cells. rewrite !KM. repeat (split; [assumption |]). exists bo, oo. split; [exact H7 |].
      rewrite (LO CW bo); [exact H8 | rewrite E; exact (ff_Spool _ _ _ _ F)].
    - intros (Ffl & Fin & Fnn). apply fresh_mk.
      + intros y fh L1 L2. rewrite KM in L1, L2. destruct (Ffl y fh L1 L2) as (FA & FB). split; [exact FA |]. rewrite KM. exact FB.
      + exact (inputs_ok_keep bm m m' (KM _ _) (KM _ _) Fin).
      + exact (floor_nn_keep bm m m' (KM _ _) Fnn).
    - pose proof Hf as (_ & (d & F) & _).
      apply (MarioFoot.mf_reg ge bm m m' _ _ _ _ (rgs_Wff CW _ _ (ff_W _ _ _ _ F)) (rgs_keep _) NB (ff_Lo _ _ _ _ F)).
      + exact KM.
      + exact (LO CW _ (ff_Spool _ _ _ _ F)).
      + intros id b ch z I S. exact (LG CW id b S (in_rd _ (rd_mf _ I)) ch z).
      + intros b S. exact (LG CW _ b S ltac:(vm_compute; reflexivity) _ _).
      + intros bc b o S L. destruct (MarioFoot.cam_dyn ge m bc b o Hl S L) as (_ & P).
        apply LD; [exact (HoleX.xg_dyn lp XG b P) |].
        destruct CW as (_ & _ & (PIN & _) & _). destruct (PIN bc S b o L) as (ga & bad & o1 & Sg & Lg & Lc).
        destruct CMB as (ga' & bad' & o1' & Sg' & Lg' & Lc').
        rewrite Sg in Sg'. injection Sg' as <-. rewrite Lg in Lg'. injection Lg' as <- <-. rewrite Lc in Lc'. injection Lc' as _ <-.
        right. right. lia.
      + intros b S. exact (LG CW _ b S ltac:(vm_compute; reflexivity) _ _).
      + exact FG.
      + intros b S. split; exact (LG CW _ b S ltac:(vm_compute; reflexivity) _ _).
      + intros ch b z _ G (_ & bc & cb' & co' & S & L & O). apply LD; [exact (HoleX.xg_dyn lp XG b G) |].
        destruct CW as (_ & _ & (PIN & _) & _). destruct (PIN bc S cb' co' L) as (ga & bad & o1 & Sg & Lg & Lc).
        destruct CMB as (ga' & bad' & o1' & Sg' & Lg' & Lc').
        rewrite Sg in Sg'. injection Sg' as <-. rewrite Lg in Lg'. injection Lg' as <- <-. rewrite Lc in Lc'. injection Lc' as <- <-.
        unfold CAM_SZ in O. destruct O as [O | [O | O]]; [left; exact O | right; left; exact O | right; right; lia].
  Qed.
End HC.
