(* ======================================================================= *)
(* SlotHole.v -- PhiW across a change of ONE slot's cells PhiW does not     *)
(* read, any slot: Mario's, a collided or the used object's included       *)
(* (GOAL 2 objects, 2026-12-25; for BhvStep.pre_keep / post_keep).         *)
(*                                                                         *)
(* RenderKeep.k_all_wc frames Mario's object whole off FieldWin's windows; *)
(* cur_obj_update writes fields outside them (oSubAction, oTimer,          *)
(* oDistanceToMario, oAngleToMario, oPrevAction).  RD lists the bytes of a *)
(* slot PhiW reads; phi_all asks equality of those and of every other      *)
(* block only.  The proof is HbKeep's section MK over RD.                  *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load surface_collision object_list_processor level_update mario
  area platform_displacement behavior_script interaction debug behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import NoAActions FloorList FloorExec FfWorld AnimData AnimWorld RenderKeep BhvVM WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require AnimKeep.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing PollKeep PlatformKeep ClearKeep BhvStep.
From SM64.Proofs.WMotRRequiresA Require ObjExit FieldWin ObjVmSwap ObjInv.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.

Ltac iow := apply ObjVmSwap.in_ow; vm_compute; reflexivity.

(* the slot table with the hitbox-height cell kept only at a bhvMario slot
   (ObjWorld.tab_at_scr_my's shape, row 4's height cell instead of oPosY) *)
(* [a, b) lies in a window of a slot PhiW reads: the gfx height (36), the
   animation (56..84, throwMatrix 80), the collision cells (118..136),
   oPosY (164), the pole position (272), oInteractType / Status (304..312),
   the hitbox height (508) and down offset (520) *)
Definition RD (a b : Z) : Prop :=
  (36 <= a /\ b <= 40) \/ (56 <= a /\ b <= 84) \/ (118 <= a /\ b <= 136) \/ (164 <= a /\ b <= 168)
  \/ (272 <= a /\ b <= 276) \/ (304 <= a /\ b <= 312) \/ (508 <= a /\ b <= 512) \/ (520 <= a /\ b <= 524).
(* the same without the gfx height: PhiW reads that cell at Mario's slot only *)
Definition RDn (a b : Z) : Prop :=
  (56 <= a /\ b <= 84) \/ (118 <= a /\ b <= 136) \/ (164 <= a /\ b <= 168)
  \/ (272 <= a /\ b <= 276) \/ (304 <= a /\ b <= 312) \/ (508 <= a /\ b <= 512) \/ (520 <= a /\ b <= 524).
Definition Slot (o : ptrofs) : Prop := exists j, 0 <= j < OW.NSLOT /\ Ptrofs.unsigned o = j * OW.OSZ.

Ltac rd := unfold RD, RDn, OFS_GFXY, O_POSY, O_INTERACT_TYPE, O_INTERACT_STATUS, HITBOX_DOWN_OFF, HITBOX_H_OFF, NUMCOLL_OFF,
  COLL_OFF, POLEPOS_OFF, FFW_THROW, FFW_HD, FFW_COLL, RAW_OFF in *; cbn [size_chunk]; lia.

Section PHI.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Notation u := Ptrofs.unsigned.
  Variables (bm : block) (m m' : mem) (mb : block) (mo : ptrofs).
  Hypothesis Lmo : Mem.load Mint32 m bm 136 = Some (Vptr mb mo).
  Hypothesis Bmb : bm <> mb.
  Hypothesis NB : Ple (Mem.nextblock m) (Mem.nextblock m').
  Hypothesis PM : forall b o k p, Plt b (Mem.nextblock m) -> Mem.perm m b o k p -> Mem.perm m' b o k p.
  (* the slots whose cells PhiW reads are kept *)
  Variable Sl : ptrofs -> Prop.
  Hypothesis Smo : Sl mo.
  Hypothesis LDb : forall ch b z, b <> mb -> Mem.load ch m' b z = Mem.load ch m b z.
  (* every slot's cells PhiW reads, and Mario's gfx height *)
  Hypothesis LDg : forall ch z, 36 <= z - u mo -> z - u mo + size_chunk ch <= 40 -> Mem.load ch m' mb z = Mem.load ch m mb z.
  Hypothesis LDr : forall ch o z, Sl o -> RDn (z - u o) (z - u o + size_chunk ch) ->
    Mem.load ch m' mb z = Mem.load ch m mb z.
  Hypothesis Scol : forall i co, 0 <= i < 4 ->
    Mem.load Mint32 m mb (u mo + COLL_OFF + 4 * i) = Some (Vptr mb co) ->
    Sl co \/ ((exists n, Mem.load Mint16signed m mb (u mo + NUMCOLL_OFF) = Some (Vint n) /\ i < Int.signed n) ->
      coll_obj_ok m (Vptr mb co) -> coll_obj_ok m' (Vptr mb co)).
  Hypothesis Suse : forall uo, Mem.load Mint32 m bm USED_OFF = Some (Vptr mb uo) ->
    (low_pole_obj m mb (u uo) -> low_pole_obj m' mb (u uo)) /\ (cannon_obj_ok m mb (u uo) -> cannon_obj_ok m' mb (u uo)).
  Hypothesis CL : forall gp, closed_by gp m -> gp mb <> None ->
    (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m'.
  Hypothesis HH : ffw_hh m' mb mo.

  Lemma mLm : forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z.
  Proof. intros ch z. apply LDb. exact Bmb. Qed.

  Lemma mLo : forall ch z, RD (z - u mo) (z - u mo + size_chunk ch) ->
    Mem.load ch m' mb z = Mem.load ch m mb z.
  Proof.
    intros ch z H. destruct H as [(A & B) | H]; [ exact (LDg ch z A B) | exact (LDr ch mo z Smo H) ].
  Qed.

  Lemma mLb : forall ch b z, b <> mb -> Mem.load ch m' b z = Mem.load ch m b z.
  Proof. exact LDb. Qed.

  Lemma mobj_eq : forall bo oo, Mem.load Mint32 m bm 136 = Some (Vptr bo oo) -> bo = mb /\ oo = mo.
  Proof. intros bo oo H. rewrite Lmo in H. injection H as <- <-. auto. Qed.

  Lemma m_hic : height_invariant bm R_noA m -> height_invariant bm R_noA m'.
  Proof.
    intros (Hs & c & Hc & Hb). split.
    - intros v Hl. apply Hs. rewrite mLm in Hl. exact Hl.
    - exists c. split; [ | exact Hb ].
      destruct Hc as (H1 & H2 & H3 & H4 & H5 & H6 & bo & oo & H7 & H8).
      destruct (mobj_eq bo oo H7) as (-> & ->).
      split; [rewrite mLm; exact H1 |]. split; [rewrite mLm; exact H2 |].
      split; [rewrite mLm; exact H3 |]. split; [rewrite mLm; exact H4 |].
      split; [rewrite mLm; exact H5 |]. split; [rewrite mLm; exact H6 |].
      exists mb, mo. split; [rewrite mLm; exact H7 |].
      rewrite mLo by rd. exact H8.
  Qed.

  (* a collided object: of another block, or a slot *)
  Lemma m_coll : forall cb co, (cb <> mb \/ Sl co) -> coll_obj_ok m (Vptr cb co) -> coll_obj_ok m' (Vptr cb co).
  Proof.
    intros cb co Hap (b & o & t & E & Lt & Hin & Hp & Hc). injection E as -> ->.
    assert (K : forall ch o', RDn o' (o' + size_chunk ch) -> Mem.load ch m' b (u o + o') = Mem.load ch m b (u o + o')).
    { intros ch o' A. destruct (eq_block b mb) as [-> | N]; [ | exact (mLb ch b _ N) ].
      destruct Hap as [N | Hs]; [ exfalso; exact (N eq_refl) | ].
      apply (LDr ch o _ Hs). replace (u o + o' - u o) with o' by lia. exact A. }
    exists b, o, t. split; [ reflexivity | ].
    split; [ rewrite K by rd; exact Lt | ].
    split; [ exact Hin | split ].
    - intros Ht. destruct (Hp Ht) as (base & top & Hi & P1 & P2 & P3).
      exists base, top. split; [ exact Hi | ]. rewrite !K by rd. auto.
    - intros Ht. destruct (Hc Ht) as (y & Hi & P1). exists y. split; [ exact Hi | ].
      rewrite K by rd. exact P1.
  Qed.

  Lemma m_world : wmotr_world bm m -> mobj_apart bm m -> wmotr_world bm m'.
  Proof.
    intros (Hw & Hc & Hfl & Hh & Hr & Hq & Ho) Hmo.
    destruct (Hmo mb mo Lmo) as (_ & P2 & P3).
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - exact I.
    - exact I.
    - intros v Hl. rewrite mLm in Hl.
      destruct (Hfl v Hl) as [Hn0 | (b & o & t & -> & Lt & Hin)]; [left; exact Hn0 | right].
      exists b, o, t. split; [reflexivity |]. split; [| exact Hin].
      rewrite (mLb _ b _ (P2 FLOOR_OFF b o (or_intror (or_intror eq_refl)) Hl)). exact Lt.
    - rewrite mLm. exact Hh.
    - rewrite mLm. exact Hr.
    - rewrite mLm. exact Hq.
    - destruct Ho as (mb' & mo' & s & n & Hl & Ls & Hs & Ln & Hn & Hall).
      destruct (mobj_eq mb' mo' Hl) as (-> & ->).
      exists mb, mo, s, n. split; [rewrite mLm; exact Hl |].
      split; [rewrite mLo by rd; exact Ls |].
      split; [exact Hs |].
      split; [rewrite mLo by rd; exact Ln |].
      split; [exact Hn |].
      intros i v Hi Hl2.
      rewrite mLo in Hl2 by rd.
      pose proof (Hall i v Hi Hl2) as Hok. pose proof Hok as (cb & co & t & -> & _).
      destruct (eq_block cb mb) as [-> | N]; [ | exact (m_coll cb co (or_introl N) Hok) ].
      destruct (Scol i co ltac:(lia) Hl2) as [S | S]; [ exact (m_coll mb co (or_intror S) Hok) | exact (S (ex_intro _ n (conj Ln (proj2 Hi))) Hok) ].
  Qed.

  Lemma m_mobj : mobj_apart bm m -> mobj_apart bm m'.
  Proof.
    intros Hmo mb' mo' Hl. rewrite mLm in Hl. destruct (mobj_eq mb' mo' Hl) as (-> & ->).
    destruct (Hmo mb mo Hl) as (P1 & P2 & P3).
    split; [exact P1 |]. split.
    - intros off sb so Hoff Hl'. rewrite mLm in Hl'. exact (P2 off sb so Hoff Hl').
    - intros i cb co Hi Hl'. rewrite mLo in Hl' by rd.
      exact (P3 i cb co Hi Hl').
  Qed.

  Lemma m_ffw_ne : ffw G bm m -> forall b, Genv.find_symbol G mario._gMarioAnimsBuf = Some b -> b <> mb.
  Proof.
    intros (_ & EX & _) b Hb.
    ffw_unpack EX.
    destruct (mobj_eq bo oo Lo) as (-> & ->).
    assert (b = ab) by congruence. subst b.
    refine (proj1 (D4 ab (or_introl _))); cbn [In]; auto 10.
  Qed.


  Lemma m_used : used_ok bm m -> used_ok bm m'.
  Proof.
    intros U a La. rewrite mLm in La. destruct (U a La) as (U1 & U2).
    assert (Ap : forall ub uo, used_apart bm m ub uo -> used_apart bm m' ub uo).
    { intros ub uo A. split; [exact (proj1 A) |]. intros mb' mo' Hl. rewrite mLm in Hl. exact (proj2 A mb' mo' Hl). }
    split.
    - intros Hp. destruct (U1 Hp) as (ub & uo & Lu & LPo & A & (S & PP) & V).
      destruct (PP mb mo Lmo) as (Eu & p & Lp & Fp & Rp). subst ub.
      exists mb, uo. split; [rewrite mLm; exact Lu |].
      split; [| split; [exact (Ap _ _ A) | split]].
      + exact (proj1 (Suse uo Lu) LPo).
      + split; [exact S |]. intros mb' mo' Hl. rewrite mLm in Hl. destruct (mobj_eq mb' mo' Hl) as (-> & ->).
        split; [reflexivity |]. exists p.
        rewrite mLo by rd. exact (conj Lp (conj Fp Rp)).
      + intros w Lv. rewrite mLm in Lv. exact (V w Lv).
    - intros Hcn. destruct (U2 Hcn) as (ub & uo & Lu & CO & A & (S & CP)).
      destruct (CP mb mo Lmo) as (Eu & CC). subst ub.
      exists mb, uo. split; [rewrite mLm; exact Lu |]. split; [| split; [exact (Ap _ _ A) |]].
      + exact (proj2 (Suse uo Lu) CO).
      + split; [exact S |]. intros mb' mo' Hl. rewrite mLm in Hl. destruct (mobj_eq mb' mo' Hl) as (-> & ->).
        split; [reflexivity |]. intros i cb co Hi Hl2.
        rewrite mLo in Hl2 by rd. exact (CC i cb co Hi Hl2).
  Qed.

  Lemma m_ffw : ffw G bm m -> ffw G bm m'.
  Proof.
    intros (Hgn & EX & FD).
    ffw_unpack EX.
    destruct (mobj_eq bo oo Lo) as (-> & ->).
    match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
    assert (Gmb : gp mb <> None) by exact (closed_load gp m Mint32 bm 136 _ HC HM Lmo).
    assert (Nab : ab <> mb)
      by (refine (proj1 (D4 ab (or_introl _))); cbn [In]; auto 10).
    assert (Hperm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p)
      by (intros b ofs k p Hb Hp; exact (PM b ofs k p Hb Hp)).
    assert (Hld : keepR rl m m').
    { intros ch b z _ Nr. apply mLb. intros ->. apply (wreg_off _ _ _ _ Nr). exact (ffw_wregF_bo _ _ _ _ FWF). }
    destruct (CL gp HC Gmb HS) as (gp' & Hg & HC').
    assert (W2 : Wff G m' gp' SZ_SURFACE rl) by exact (Wff_keep2 G m m' rl NB Hperm Hld gp gp' Hg W).
    pose proof (wptr_keep_rl G bm m m' _ FWF Hgn Hld) as WK.
    apply (ffw_rebuild_ch G bm m m' _ gp' FWF (Ple_trans _ _ _ Hgn NB) NB Hg HC' WK); ffw_simpl.
    - exact W2.
    - exact (floor_data_keep2 G m m' rl NB Hperm Hld gp W WK FD).
    - intros z ch _. apply mLm.
    - exact (mLb Mint32 ab 8 Nab).
    - apply mLo; rd.
    - apply mLo; rd.
    - intros i cb co Hi Hl. rewrite mLo in Hl by rd.
      exact (conj (Co i cb co Hi Hl) (Cd i cb co Hi Hl)).
    - exact HH.
    - apply (ffw_surf_ok_kept G bm m m' _ FWF). intros z ch _. apply mLm.
  Qed.

  Lemma m_anim_w : ffw G bm m -> AnimWorld.anim_w G bm m -> AnimWorld.anim_w G bm m'.
  Proof.
    intros (Hgn & EX & FD) AW.
    ffw_unpack EX.
    destruct (mobj_eq bo oo Lo) as (-> & ->).
    destruct AW as (ab' & bga & bauc & btab & otab & bt' & ot' & mb' & mo' & B & ST).
    pose proof B as (Sab & Sga & Sau & L0 & L8 & Lm & Sy & E1 & E2 & E3 & E4 & (E5 & RG) & Z1 & Z2 & Z3
                     & P & T & GA & TA & AC & Hbm).
    assert (ab' = ab) by congruence. subst ab'.
    rewrite Lb in L8. injection L8 as <- <-.
    destruct (mobj_eq mb' mo' Lm) as (-> & ->).
    match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
    assert (Nab : ab <> mb)
      by (refine (proj1 (D4 ab (or_introl _))); cbn [In]; auto 10).
    assert (Hperm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p)
      by (intros b ofs k p Hb Hp; exact (PM b ofs k p Hb Hp)).
    assert (Hld : keepR rl m m').
    { intros ch b z _ Nr. apply mLb. intros ->. apply (wreg_off _ _ _ _ Nr). exact (ffw_wregF_bo _ _ _ _ FWF). }
    assert (NT : forall id b, Genv.find_symbol G id = Some b -> b <> btab)
      by (intros id b H; exact (proj1 (Sy id b H))).
    pose proof (AnimKeep.tab_roff G bm m _ _ _ _ _ FWF B) as Ntab. ffw_simpl_in Ntab.
    assert (Nga : ~ rblk rl bga).
    { pose proof (proj2 (Sy _ _ Sga)) as Gbt.
      refine (ffw_rl_not_sym G bm m _ _ bga FWF Sga ltac:(vm_compute; reflexivity) _ _ _);
        cbn [fw_bo fw_bt];
        first [ congruence | exact (AnimKeep.symne_ids G _ _ _ _ Sga Hbm eq_refl)
              | exact (not_eq_sym (AnimKeep.symne_ids G _ _ _ _ Hbm Sga eq_refl)) ]. }
    pose proof (anim_base_keep G bm m m' gp rl ab bga bauc btab otab bt ot mb mo B W Ntab Nga
                  NB Hperm Hld (mLm Mint32 136) (mLb Mint32 ab 0 Nab)
                  (mLb Mint32 ab 8 Nab) (mLm Mint32 144) (mLm Mint32 156)) as B'.
    exists ab, bga, bauc, btab, otab, bt, ot, mb, mo. split; [exact B' |].
    intros a La0 Ia. rewrite mLm in La0. pose proof (ST a La0 Ia) as Sa.
    destruct Sa as [((i & Li0 & Ni) & C) | (k & Hk & (A1 & A2 & A3 & A4 & Fr & A6))].
    - left. split.
      + exists i. rewrite mLo by rd. split; assumption.
      + rewrite (mLb Mint32 ab 4 Nab). exact C.
    - right. exists k. split; [exact Hk |].
      split; [rewrite (mLb Mint32 ab 4 Nab); exact A1 |].
      split; [rewrite mLo by rd; exact A2 |].
      split; [rewrite mLo by rd; exact A3 |].
      split; [rewrite mLo by rd; exact A4 |].
      split; [ destruct Fr as (f & Rf & L64); exists f; split;
               [ exact Rf | rewrite mLo by rd; exact L64 ] | ].
      intros rel ch v Hin. rewrite (mLb ch bt _ E3). exact (A6 rel ch v Hin).
  Qed.

  Lemma m_ffw_ne_rd : ffw G bm m -> lvl_w G m -> forall b,
    lw_blk G m b \/ Genv.find_symbol G mario._gMarioAnimsBuf = Some b -> b <> mb.
  Proof.
    intros (_ & EX & _) LW b Hb.
    ffw_unpack EX.
    destruct (mobj_eq bo oo Lo) as (-> & ->).
    exact (lvl_rd_not_sym G m b _ _ LW Hb (ff_Spool _ _ _ _ FWF) ltac:(vm_compute; reflexivity)).
  Qed.

  Lemma m_lvl : ffw G bm m -> lvl_w G m -> lvl_w G m'.
  Proof.
    intros Hf Hl.
    apply (AnimKeep.lvl_w_keep_ne G m m' (fun b => b <> mb)); [ | | exact Hl ].
    - intros b Hb. exact (m_ffw_ne_rd Hf Hl b Hb).
    - intros ch b z N. exact (mLb ch b z N).
  Qed.

  Theorem m_allS : phiw lp bm m -> phiw lp bm m'.
  Proof.
    intros (Hh & Hw & Hmo & Hf & Hu & Haw & Hl).
    split; [exact (m_hic Hh) |]. split; [exact (m_world Hw Hmo) |].
    split; [exact (m_mobj Hmo) |].
    split; [exact (m_ffw Hf) |]. split; [exact (m_used Hu) |].
    split; [exact (m_anim_w Hf Haw) |]. exact (m_lvl Hf Hl).
  Qed.
End PHI.
Theorem m_all : forall lp bm m m' mb mo, Mem.load Mint32 m bm 136 = Some (Vptr mb mo) -> bm <> mb -> Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall b o k p, Plt b (Mem.nextblock m) -> Mem.perm m b o k p -> Mem.perm m' b o k p) -> Slot mo ->
  (forall ch b z, b <> mb -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall ch z, 36 <= z - Ptrofs.unsigned mo -> z - Ptrofs.unsigned mo + size_chunk ch <= 40 -> Mem.load ch m' mb z = Mem.load ch m mb z) ->
  (forall ch o z, Slot o -> RDn (z - Ptrofs.unsigned o) (z - Ptrofs.unsigned o + size_chunk ch) -> Mem.load ch m' mb z = Mem.load ch m mb z) ->
  (forall i co, 0 <= i < 4 -> Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i) = Some (Vptr mb co) -> Slot co) ->
  (forall uo, Mem.load Mint32 m bm USED_OFF = Some (Vptr mb uo) -> Slot uo) ->
  (forall gp, closed_by gp m -> gp mb <> None -> (forall id b, Genv.find_symbol (lp_ge lp) id = Some b -> gp b <> None) ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m') ->
  ffw_hh m' mb mo -> phiw lp bm m -> phiw lp bm m'.
Proof.
  intros lp bm m m' mb mo A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12.
  refine (m_allS lp bm m m' mb mo A1 A2 A3 A4 Slot A5 A6 A7 A8 (fun i co Hi L => or_introl (A9 i co Hi L)) _ A11 A12).
  intros uo Lu. pose proof (A10 uo Lu) as Su.
  assert (Ku : forall ch o', RDn o' (o' + size_chunk ch) -> Mem.load ch m' mb (Ptrofs.unsigned uo + o') = Mem.load ch m mb (Ptrofs.unsigned uo + o')).
  { intros ch o' H1. apply (A8 ch uo _ Su). replace (Ptrofs.unsigned uo + o' - Ptrofs.unsigned uo) with o' by lia. exact H1. }
  split.
  - intros (base & top & Hin & Ht & P1 & P2 & P3). exists base, top. split; [exact Hin |]. split; [exact Ht |]. rewrite !Ku by rd. auto.
  - intros (y & Hin & P1). exists y. split; [exact Hin |]. rewrite Ku by rd. exact P1.
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. obj_w across a change of one slot's bytes off SPW, whatever script   *)
(*    it runs, bit 0 of its activeFlags kept (GsfrKeep's section GK with the hole off every cell a        *)
(*    clause reads at a special slot).  SPW: the node type, links, parents, *)
(*    flags and collision cells, the position, field 27, the angle         *)
(*    velocities, the interact type / status, BP2, oAction, the home,      *)
(*    oBehParams, the VM cells to oBehavior, collisionData, respawnInfo.   *)
(*    The timer and the previous action are read by the cannon's           *)
(*    trajectory only: KT.                                                 *)
(* ---------------------------------------------------------------------- *)
Definition SPWL : list (Z * Z) :=
  [(4, 20); (96, 108); (118, 136); (160, 172); (244, 248); (276, 288); (304, 312); (324, 328); (332, 336);
   (356, 368); (392, 396); (460, 528); (536, 540); (604, 608); (0, 2); (48, 52)].
Definition SPW (a b : Z) : Prop :=
  (4 <= a /\ b <= 20) \/ (96 <= a /\ b <= 108) \/ (118 <= a /\ b <= 136) \/ (160 <= a /\ b <= 172)
  \/ (244 <= a /\ b <= 248) \/ (276 <= a /\ b <= 288) \/ (304 <= a /\ b <= 312) \/ (324 <= a /\ b <= 328)
  \/ (332 <= a /\ b <= 336) \/ (356 <= a /\ b <= 368) \/ (392 <= a /\ b <= 396) \/ (460 <= a /\ b <= 528)
  \/ (536 <= a /\ b <= 540) \/ (604 <= a /\ b <= 608) \/ (0 <= a /\ b <= 2)
  \/ (48 <= a /\ b <= 52).
(* the same without the interact type and the hitbox radius and height: a pole's own update sets them (HPl) *)
Definition SPW0 (a b : Z) : Prop :=
  (4 <= a /\ b <= 20) \/ (96 <= a /\ b <= 108) \/ (118 <= a /\ b <= 136) \/ (160 <= a /\ b <= 172)
  \/ (244 <= a /\ b <= 248) \/ (276 <= a /\ b <= 288) \/ (308 <= a /\ b <= 312) \/ (324 <= a /\ b <= 328)
  \/ (332 <= a /\ b <= 336) \/ (356 <= a /\ b <= 368) \/ (392 <= a /\ b <= 396) \/ (460 <= a /\ b <= 504)
  \/ (512 <= a /\ b <= 528) \/ (536 <= a /\ b <= 540) \/ (604 <= a /\ b <= 608) \/ (0 <= a /\ b <= 2)
  \/ (48 <= a /\ b <= 52).
Lemma SPW0_in : forall a b, SPW0 a b -> SPW a b.
Proof. intros a b H. unfold SPW0, SPW in *. lia. Qed.
Definition spw_b (a b : Z) : bool := existsb (fun r => (fst r <=? a) && (b <=? snd r)) SPWL.
Lemma poles_sp : In OW.POLES OW.sp_scripts.
Proof.
  assert (A : existsb (Pos.eqb OW.POLES) OW.sp_scripts = true) by (vm_compute; reflexivity).
  apply existsb_exists in A as (x & Hx & E). apply Pos.eqb_eq in E. rewrite E. exact Hx.
Qed.
Lemma spw_b_ok : forall a b, spw_b a b = true -> SPW a b.
Proof.
  intros a b H. unfold spw_b, SPWL in H. cbn [existsb fst snd] in H. unfold SPW.
  rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le in H. lia.
Qed.

(* bit 0 (ACTIVE) of the activeFlags of the slot at o: all obj_w reads of
   them at a listed slot (cur_obj_update's tail changes bits 1 and 3) *)
Definition fb0 (m : mem) (pool : block) (o : Z) : option int :=
  match Mem.load Mint16signed m pool (o + OW.O_FLAGS) with Some (Vint f) => Some (Int.and f Int.one) | _ => None end.

Section OWH.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z).

  Hypothesis Kd : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ SPW0 off (off + size_chunk ch)) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  (* the interact type and the hitbox: kept, or a pole's as its own update sets them *)
  Hypothesis HPl : (forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> SPW off (off + size_chunk ch) ->
      Mem.load ch m' pool (k0 * OW.OSZ + off) = Mem.load ch m pool (k0 * OW.OSZ + off))
    \/ (OW.runs ge pool m k0 OW.POLES = true
        /\ (Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 m pool (k0 * OW.OSZ + O_INTERACT_TYPE)
            \/ Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint (Int.repr INTERACT_POLE)))
        /\ (forall p, Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_BPARAMS) = Some (Vint p) ->
              Mem.load Mfloat32 m' pool (k0 * OW.OSZ + HITBOX_H_OFF) = Some (f32z (Z.land (Z.shiftr (Int.unsigned p) 16) 255 * 10)))).
  (* the cannon trajectory reads the timer and the previous action *)
  Hypothesis KT : OW.can_traj ge pool m k0 -> OW.can_traj ge pool m' k0.
  Hypothesis KF : fb0 m' pool (k0 * OW.OSZ) = fb0 m pool (k0 * OW.OSZ).

  Ltac sd := unfold SPW, SPW0, OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.O_NEXT, OW.O_PREV, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.G_PREV, OW.G_NEXT, OW.G_PAR, OW.O_PARENT,
    OW.O_COLL, OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, OW.O_INTSTAT,
    OW.O_NCOLL, OW.O_COLLS, OW.O_BPARAMS, RAW_OFF in *; cbn [size_chunk]; lia.

  Lemma fb_d : forall k, fb0 m' pool (k * OW.OSZ) = fb0 m pool (k * OW.OSZ).
  Proof.
    intros k. destruct (Z.eq_dec k k0) as [-> | N]; [ exact KF | ]. unfold fb0. rewrite Kd by sd. reflexivity.
  Qed.
  Lemma act_f : forall k c, (exists f, Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = c) ->
    exists f, Mem.load Mint16signed m' pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = c.
  Proof.
    intros k c (f & L & E). pose proof (fb_d k) as H. unfold fb0 in H. rewrite L in H.
    destruct (Mem.load Mint16signed m' pool (k * OW.OSZ + OW.O_FLAGS)) as [[| f' | | | |] |]; try discriminate H.
    assert (H' : Int.and f' Int.one = Int.and f Int.one) by congruence.
    exists f'. split; [ reflexivity | rewrite H'; exact E ].
  Qed.

  Lemma ld32_d : forall k off, 0 <= off -> off + 4 <= OW.OSZ ->
    (k <> k0 \/ SPW0 off (off + 4)) ->
    OW.ld32 m' pool (k * OW.OSZ + off) = OW.ld32 m pool (k * OW.OSZ + off).
  Proof. intros k off A B C. unfold OW.ld32. rewrite !CM.load_eq. apply Kd; assumption. Qed.

  Lemma runs_d : forall k id, OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof. intros k id. unfold OW.runs. rewrite ld32_d by sd. reflexivity. Qed.

  Ltac k6 := exact I.
  Lemma ne_of_runs : forall k id, OW.runs ge pool m k id = true -> True -> True.
  Proof. intros; exact I. Qed.
  Lemma sp_ne : forall k, OW.sp_vm ge pool m k -> True.
  Proof. intros; exact I. Qed.

  Lemma ring_from_d : forall hb, (forall z, OW.ld32 m' hb z = OW.ld32 m hb z) ->
    forall n ho prev cur, OW.ring_from m' pool hb ho prev cur n = OW.ring_from m pool hb ho prev cur n.
  Proof.
    intros hb Kh n. induction n as [| n IH]; intros ho prev cur; cbn [OW.ring_from]; [ reflexivity | ].
    destruct cur; try reflexivity.
    destruct (eq_block b hb && Z.eqb (Ptrofs.unsigned i) ho); [ rewrite Kh; reflexivity | ].
    destruct (eq_block b pool); [ | reflexivity ].
    destruct (OW.slot_of (Ptrofs.unsigned i)) eqn:E; [ | reflexivity ].
    destruct (PK.slot_of_eq _ _ E) as (Eo & _). rewrite Eo.
    rewrite !ld32_d by sd.
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_PREV)); [ | reflexivity ].
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
    destruct (OW.veqb v prev); [ | reflexivity ].
    rewrite IH. reflexivity.
  Qed.

  Lemma rings_dP : forall la, (forall z, OW.ld32 m' la z = OW.ld32 m la z) ->
    OW.rings m' pool la = OW.rings m pool la.
  Proof.
    intros la Kl. unfold OW.rings.
    assert (E : map (OW.ring_i m' pool la) (seq 0 OW.NLIST) = map (OW.ring_i m pool la) (seq 0 OW.NLIST)).
    { apply map_ext. intros i. unfold OW.ring_i. rewrite Kl.
      destruct (OW.ld32 m la (Z.of_nat i * OW.NODESZ + OW.O_NEXT)); [ | reflexivity ].
      apply ring_from_d; assumption. }
    rewrite E. reflexivity.
  Qed.

  Lemma free_from_d : forall n cur, OW.free_from m' pool cur n = OW.free_from m pool cur n.
  Proof.
    intros n. induction n as [| n IH]; intros cur; cbn [OW.free_from]; [ reflexivity | ].
    destruct (OW.veqb cur Vnullptr); [ reflexivity | ].
    destruct cur; try reflexivity.
    destruct (eq_block b pool); [ | reflexivity ].
    destruct (OW.slot_of (Ptrofs.unsigned i)) eqn:E; [ | reflexivity ].
    destruct (PK.slot_of_eq _ _ E) as (Eo & _). rewrite Eo.
    rewrite ld32_d by sd.
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
    rewrite IH. reflexivity.
  Qed.

  Lemma is_bhv_d : forall k id, OW.is_bhv ge pool m k id -> OW.is_bhv ge pool m' k id.
  Proof. intros k id (b & Hs & L). exists b. rewrite Kd by sd. exact (conj Hs L). Qed.

  Lemma is_bhv_d' : forall k id, OW.is_bhv ge pool m' k id -> OW.is_bhv ge pool m k id.
  Proof. intros k id (b & Hs & L). exists b. rewrite Kd in L by sd. exact (conj Hs L). Qed.

  Lemma is_bhv_b_d : forall id k, OW.is_bhv_b ge pool m' id k = OW.is_bhv_b ge pool m id k.
  Proof. intros id k. unfold OW.is_bhv_b. rewrite ld32_d by sd. reflexivity. Qed.

  Lemma script_d : forall k, OW.script_ok ge pool m k -> OW.script_ok ge pool m' k.
  Proof.
    intros k (id & b & o & Hin & Hs & L). exists id, b, o. rewrite Kd by sd. exact (conj Hin (conj Hs L)).
  Qed.

  Lemma script12_d : forall k, OW.script12_ok ge pool m k -> OW.script12_ok ge pool m' k.
  Proof.
    intros k (id & b & o & Hin & Hs & L). exists id, b, o. rewrite Kd by sd. exact (conj Hin (conj Hs L)).
  Qed.

  Lemma vm_d : forall k, OW.vm_ok ge pool m k -> OW.vm_ok ge pool m' k.
  Proof.
    intros k (st & Hin & (b & Hs & L1) & L2 & F). exists st.
    pose proof (PK.vm_depth st Hin) as Dp.
    split; [ exact Hin | split; [ exists b; rewrite Kd by sd; exact (conj Hs L1) | split ] ].
    - rewrite Kd by sd. exact L2.
    - intros n f Hn. pose proof (F n f Hn) as Fn.
      assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
      unfold OW.stk_cell in *. rewrite <- Z.add_assoc in *.
      rewrite Kd by sd. exact Fn.
  Qed.

  Lemma vm_at_d : forall k st, In st BhvVM.vm_tab -> OW.vm_at ge pool m k st -> OW.vm_at ge pool m' k st.
  Proof.
    intros k st Hin ((b & Hs & L1) & L2 & F).
    pose proof (PK.vm_depth st Hin) as Dp.
    split; [ exists b; rewrite Kd by sd; exact (conj Hs L1) | split ].
    - rewrite Kd by sd. exact L2.
    - intros n f Hn. pose proof (F n f Hn) as Fn.
      assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
      unfold OW.stk_cell in *. rewrite <- Z.add_assoc in *.
      rewrite Kd by sd. exact Fn.
  Qed.

  Lemma sp_vm_d : forall k, OW.sp_vm ge pool m k -> OW.sp_vm ge pool m' k.
  Proof. intros k (st & Hin & Hsp & V). exists st. exact (conj Hin (conj Hsp (vm_at_d k st Hin V))). Qed.

  Lemma act_tie : forall bh t, In (bh, t) OW.act_pairs -> In bh OW.tie_bhvs.
  Proof.
    intros bh t H. unfold OW.act_pairs in H. cbn [In] in H. unfold OW.tie_bhvs. cbn [In].
    destruct H as [E | [E | [E | []]]]; injection E as <- _; tauto.
  Qed.
  Lemma act_d : forall k, (forall bh, In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> True) ->
    OW.act_ok ge pool m k -> OW.act_ok ge pool m' k.
  Proof.
    intros k T H bh t Hin Hb. pose proof (T bh (act_tie bh t Hin) (is_bhv_d' k bh Hb)) as Nk. destruct (H bh t Hin (is_bhv_d' k bh Hb)) as (a & La & R).
    exists a. rewrite Kd by sd. exact (conj La R).
  Qed.

  Lemma full : forall k, k <> k0 \/ k = k0 /\ (forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> SPW off (off + size_chunk ch) ->
      Mem.load ch m' pool (k0 * OW.OSZ + off) = Mem.load ch m pool (k0 * OW.OSZ + off)) ->
    forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> SPW off (off + size_chunk ch) ->
      Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  Proof. intros k [N | (-> & H)] ch off A B C; [ exact (Kd ch k off A B (or_introl N)) | exact (H ch off A B C) ]. Qed.
  Lemma one_run : forall id id', OW.runs ge pool m k0 id = true -> OW.runs ge pool m k0 id' = true -> id = id'.
  Proof.
    intros id id' R R'. unfold OW.runs in R, R'. destruct (OW.ld32 m pool (k0 * OW.OSZ + OW.O_CMD)) as [[| | | | | bc oc] |]; try discriminate R.
    unfold OW.sym_is in R, R'. destruct (Genv.find_symbol ge id) as [b |] eqn:Hs; [ | discriminate R ].
    destruct (Genv.find_symbol ge id') as [b' |] eqn:Hs'; [ | discriminate R' ].
    apply Pos.eqb_eq in R. apply Pos.eqb_eq in R'. subst b b'. exact (Genv.genv_vars_inj _ _ _ Hs Hs').
  Qed.
  Lemma pole_new : OW.pole_pin m pool (k0 * OW.OSZ) ->
    (forall p, Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_BPARAMS) = Some (Vint p) ->
       Mem.load Mfloat32 m' pool (k0 * OW.OSZ + HITBOX_H_OFF) = Some (f32z (Z.land (Z.shiftr (Int.unsigned p) 16) 255 * 10))) ->
    OW.pole_pin m' pool (k0 * OW.OSZ) /\ pole_obj_ok m' pool (k0 * OW.OSZ) /\ pole_xz_ok m' pool (k0 * OW.OSZ).
  Proof.
    intros (x & z & base & top & p & I & Lx & Ly & Lz & Ld & Lp & E) HH. pose proof (HH p Lp) as Lh. rewrite E in Lh.
    split; [ | split ].
    - exists x, z, base, top, p. rewrite !Kd by sd. exact (conj I (conj Lx (conj Ly (conj Lz (conj Ld (conj Lp E)))))).
    - exists base, top. split; [ exact (WMotRLevel.pole_xz_in_list _ _ _ _ I) | ]. rewrite !Kd by sd. exact (conj Ly (conj Ld Lh)).
    - exists x, z, base, top. split; [ exact I | ]. rewrite !Kd by sd. exact (conj Lx (conj Ly Lz)).
  Qed.
  Lemma kind_d : forall k, (k = k0 -> OW.pin_at ge pool m k0) -> OW.kind_ok pool m k -> OW.kind_ok pool m' k.
  Proof.
    intros k Pk (t & Lt & Hin & Hp & Hc & Hpx & Hcx).
    assert (Q : (k <> k0 \/ k = k0 /\ (forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> SPW off (off + size_chunk ch) ->
      Mem.load ch m' pool (k0 * OW.OSZ + off) = Mem.load ch m pool (k0 * OW.OSZ + off))) \/ k = k0).
    { destruct (Z.eq_dec k k0) as [E | N]; [ right; exact E | left; left; exact N ]. }
    assert (Can : Int.unsigned t = INTERACT_CANNON_BASE -> cannon_obj_ok m' pool (k * OW.OSZ) /\ cannon_xz_ok m' pool (k * OW.OSZ)).
    { intros E. destruct (Hc E) as (y & Hy & L). destruct (Hcx E) as (x & z & y' & dj & Hy' & Hdj & L1 & L2 & L3). split.
      - exists y. rewrite Kd by sd. exact (conj Hy L).
      - exists x, z, y', dj. rewrite !Kd by sd. exact (conj Hy' (conj Hdj (conj L1 (conj L2 L3)))). }
    assert (Go : (forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> SPW off (off + size_chunk ch) ->
      Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off)) -> OW.kind_ok pool m' k).
    { intros Kf. exists t.
      split; [ rewrite Kf by sd; exact Lt | split; [ exact Hin | split; [ | split; [ intros E; exact (proj1 (Can E)) | split; [ | intros E; exact (proj2 (Can E)) ] ] ] ] ].
      - intros E. destruct (Hp E) as (base & top & Hb & L1 & L2 & L3). exists base, top. rewrite !Kf by sd. exact (conj Hb (conj L1 (conj L2 L3))).
      - intros E. destruct (Hpx E) as (x & z & base & top & Hb & L1 & L2 & L3). exists x, z, base, top. rewrite !Kf by sd. exact (conj Hb (conj L1 (conj L2 L3))). }
    destruct Q as [Q | ->]; [ exact (Go (full k Q)) | ].
    destruct HPl as [H | (R & HTy & HH)]; [ exact (Go H) | ].
    destruct (pole_new (proj1 (proj2 (Pk eq_refl)) R) HH) as (_ & P1 & P2).
    destruct HTy as [HTy | HTy]; [ exists t; rewrite HTy | exists (Int.repr INTERACT_POLE) ].
    - exact (conj Lt (conj Hin (conj (fun _ => P1) (conj (fun E => proj1 (Can E)) (conj (fun _ => P2) (fun E => proj2 (Can E))))))).
    - split; [ exact HTy | split; [ vm_compute; tauto | split; [ exact (fun _ => P1) | split; [ | split; [ exact (fun _ => P2) | ] ] ] ] ]; intros E; vm_compute in E; discriminate E.
  Qed.

  Lemma old_ty : forall k t, Mem.load Mint32 m' pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) \/ (k = k0 /\ OW.runs ge pool m k0 OW.POLES = true).
  Proof.
    intros k t L. destruct (Z.eq_dec k k0) as [-> | N]; [ | left; rewrite <- L; symmetry; apply Kd; sd ].
    destruct HPl as [H | (R & _)]; [ left; rewrite <- L; symmetry; apply H; sd | right; exact (conj eq_refl R) ].
  Qed.

  Lemma red_d : forall k, (forall bh, In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> True) ->
    OW.red_ok ge pool m k -> OW.red_ok ge pool m' k.
  Proof.
    intros k T (N & R). split.
    - intros Hb. exact (N (is_bhv_d' k _ Hb)).
    - intros Hb. pose proof (T behavior_data._bhvHiddenRedCoinStar ltac:(do 3 right; left; reflexivity) (is_bhv_d' k _ Hb)) as Nk.
      destruct (R (is_bhv_d' k _ Hb)) as (c & Lc & Rc). exists c. rewrite Kd by sd. exact (conj Lc Rc).
  Qed.

  Lemma sdyn_d : forall k, OW.sdyn ge pool m' k = OW.sdyn ge pool m k.
  Proof. intros k. unfold OW.sdyn. rewrite !runs_d. reflexivity. Qed.

  Lemma coll_set_d : forall k, OW.coll_set ge pool m k -> OW.coll_set ge pool m' k.
  Proof.
    intros k. apply (OW.coll_set_ext ge pool m m' k); apply Kd; sd.
  Qed.

  (* the script keyed clauses: vacuous at k0 *)
  Lemma cmd_runs : forall k id b o, Genv.find_symbol ge id = Some b ->
    OW.ld32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o) -> OW.runs ge pool m k id = true.
  Proof. intros k id b o Hs L. unfold OW.runs. rewrite L. unfold OW.sym_is. rewrite Hs. apply Pos.eqb_refl. Qed.

  Lemma can_traj_d : forall k, OW.can_traj ge pool m k -> OW.can_traj ge pool m' k.
  Proof.
    intros k H. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact (KT H) | ].
    refine (OW.can_traj_eq ge pool m m' k _ _ H); [ | apply ld32_d; sd ].
    intros ch off Hoff Hch. assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
    unfold OW.traj_offs in Hoff. cbn [In] in Hoff.
    apply Kd; rewrite ?Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]; sd.
  Qed.
  Lemma can_pin_d : forall k, OW.can_pin ge pool m k -> OW.can_pin ge pool m' k.
  Proof.
    intros k H b o Hb L. rewrite ld32_d in L by sd.
    pose proof (ne_of_runs k _ (cmd_runs k _ b o Hb L) ltac:(k6)) as Nk.
    rewrite Kd by sd. exact (H b o Hb L).
  Qed.

  Lemma tab_key : forall r, In r OW.slot_tab ->
    forall c, In c (OW.tr_cells r) -> 0 <= snd c /\ snd c + size_chunk (fst c) <= OW.OSZ /\ SPW (snd c) (snd c + size_chunk (fst c)).
  Proof.
    assert (A : forallb (fun r => forallb (fun c => (0 <=? snd c) && (snd c + size_chunk (fst c) <=? OW.OSZ)
                 && spw_b (snd c) (snd c + size_chunk (fst c))) (OW.tr_cells r)) OW.slot_tab = true)
      by (vm_compute; reflexivity).
    intros r Hr c Hc. pose proof (proj1 (forallb_forall _ _) A r Hr) as E. cbv beta in E.
    pose proof (proj1 (forallb_forall _ _) E c Hc) as E'. cbv beta in E'. apply andb_prop in E' as [E' E5].
    apply andb_prop in E' as [E3 E4]. apply Z.leb_le in E3. apply Z.leb_le in E4. exact (conj E3 (conj E4 (spw_b_ok _ _ E5))).
  Qed.
  Lemma tab_np : forall r, In r OW.slot_tab -> Pos.eqb (OW.tr_s r) OW.POLES = false.
  Proof.
    assert (A : forallb (fun r => negb (Pos.eqb (OW.tr_s r) OW.POLES)) OW.slot_tab = true) by (vm_compute; reflexivity).
    intros r Hr. exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A r Hr)).
  Qed.
  Lemma tab_d : forall k, OW.tab_at ge pool m k -> OW.tab_at ge pool m' k.
  Proof.
    intros k H.
    assert (Q : (forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> SPW off (off + size_chunk ch) ->
      Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off)) \/ (k = k0 /\ OW.runs ge pool m k0 OW.POLES = true)).
    { destruct (Z.eq_dec k k0) as [-> | N]; [ | left; exact (full k (or_introl N)) ]. destruct HPl as [Hk | (R & _)]; [ left; exact Hk | right; exact (conj eq_refl R) ]. }
    unfold OW.tab_at in *. rewrite forallb_forall in *. intros r Hr. specialize (H r Hr).
    pose proof (tab_key r Hr) as Hcl. unfold OW.row_b in *. rewrite ld32_d by sd.
    destruct (Genv.find_symbol ge (OW.tr_s r)) as [b |] eqn:Hs; [ | reflexivity ].
    destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b' o'] |] eqn:L; try reflexivity.
    destruct (Pos.eqb b' b) eqn:Eb; [ | reflexivity ]. apply Pos.eqb_eq in Eb. subst b'.
    assert (Ec : OW.rd_cells m' pool (k * OW.OSZ) (OW.tr_cells r) = OW.rd_cells m pool (k * OW.OSZ) (OW.tr_cells r)).
    { unfold OW.rd_cells. apply map_ext_in. intros c Hc. rewrite !CM.load_eq. destruct (Hcl c Hc) as (? & ? & ?).
      destruct Q as [Kf | (-> & R)]; [ apply Kf; assumption | exfalso ].
      assert (R' : OW.runs ge pool m k0 (OW.tr_s r) = true) by (unfold OW.runs; rewrite L; unfold OW.sym_is; rewrite Hs; apply Pos.eqb_refl).
      pose proof (tab_np r Hr) as Np. rewrite (one_run _ _ R' R), Pos.eqb_refl in Np. discriminate Np. }
    rewrite Ec. exact H.
  Qed.
  Lemma pin_d : forall k, OW.pin_at ge pool m k -> OW.pin_at ge pool m' k.
  Proof.
    intros k H.
    assert (Go : (forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> SPW off (off + size_chunk ch) ->
      Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off)) -> OW.pin_at ge pool m' k).
    { intros Kf. apply (OW.pin_at_eq ge pool m m' k (fun id _ => runs_d k id));
        [ | exact (can_pin_d k) | exact (can_traj_d k) | exact (tab_d k) | exact H ].
      intros ch off Hoff Hch.
      assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
      unfold OW.pin_offs0 in Hoff. cbn [In] in Hoff.
      apply Kf; rewrite ?Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; sd. }
    destruct (Z.eq_dec k k0) as [-> | N]; [ | exact (Go (full k (or_introl N))) ].
    destruct HPl as [Hk | (R & HTy & HH)]; [ exact (Go Hk) | ].
    destruct H as (T & P & Cp & Ct & Tb). destruct (pole_new (P R) HH) as (P0 & _).
    assert (Nr : forall id, Pos.eqb id OW.POLES = false -> OW.runs ge pool m' k0 id = true -> False).
    { intros id N R'. rewrite runs_d in R'. rewrite (one_run id OW.POLES R' R), Pos.eqb_refl in N. discriminate N. }
    split; [ | split; [ intros _; exact P0 | split; [ exact (can_pin_d k0 Cp) | split; [ exact (can_traj_d k0 Ct) | exact (tab_d k0 Tb) ] ] ] ].
    intros t L. split; [ intros _; rewrite runs_d; exact R | split; [ | split ] ].
    - intros E. destruct HTy as [HTy | HTy]; rewrite HTy in L; [ rewrite runs_d; exact (proj1 (proj2 (T t L)) E) | injection L as <-; vm_compute in E; discriminate E ].
    - intros R'. destruct (Nr OW.CANS ltac:(vm_compute; reflexivity) R').
    - intros E. destruct HTy as [HTy | HTy]; rewrite HTy in L; [ rewrite runs_d; exact (proj2 (proj2 (proj2 (T t L))) E) | injection L as <-; vm_compute in E; discriminate E ].
  Qed.

  Lemma rc_pend_d : forall j k, OW.rc_pend ge pool m' j k = OW.rc_pend ge pool m j k.
  Proof.
    intros j k. unfold OW.rc_pend. rewrite runs_d. unfold OW.rc_done. rewrite ld32_d by sd. rewrite !CM.load_eq.
    pose proof (fb_d k) as H. unfold fb0 in H.
    destruct (Mem.load Mint16signed m' pool (k * OW.OSZ + OW.O_FLAGS)) as [[| fa | | | |] |];
      destruct (Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS)) as [[| fc | | | |] |];
      try discriminate H; try reflexivity.
    assert (H' : Int.and fa Int.one = Int.and fc Int.one) by congruence.
    rewrite H'. reflexivity.
  Qed.
  Lemma hsc_d : forall j, OW.runs ge pool m j OW.HSTARS = true ->
    Mem.load Mint32 m' pool (j * OW.OSZ + OW.O_HSCOUNT) = Mem.load Mint32 m pool (j * OW.OSZ + OW.O_HSCOUNT).
  Proof. intros j R. pose proof (ne_of_runs j _ R ltac:(k6)) as Nk. apply Kd; sd. Qed.
  Lemma coin2_at_d : forall k, OW.coin2_at ge pool m k -> OW.coin2_at ge pool m' k.
  Proof.
    intros k (R & (b & Hb & B) & (Px & Py & Pz) & F & S). pose proof (ne_of_runs k _ R ltac:(k6)) as Nk.
    split; [ rewrite runs_d; exact R | split; [ exists b; rewrite Kd by sd; exact (conj Hb B) | ] ].
    split; [ unfold OW.can_pos; rewrite !Kd by sd; exact (conj Px (conj Py Pz)) | ].
    split; [ exact (act_f k _ F) | rewrite Kd by sd; exact S ].
  Qed.

  (* the count: read at hidden-star slots only *)
  Lemma rcount_d : forall rs, OW.rcount_ok ge pool m rs -> OW.rcount_ok ge pool m' rs.
  Proof.
    intros rs C j c Hj Rj Lj. rewrite runs_d in Rj. rewrite (hsc_d j Rj) in Lj.
    pose proof (C j c Hj Rj Lj) as Hc. unfold OW.rc_cnt in *.
    assert (L : (List.length (filter (OW.rc_pend ge pool m' j) (concat rs))
                 <= List.length (filter (OW.rc_pend ge pool m j) (concat rs)))%nat).
    { apply OW.filter_len_mono. intros k _ E.
      rewrite rc_pend_d in E. exact E. }
    lia.
  Qed.


  Hypothesis Hpool : Genv.find_symbol ge object_list_processor._gObjectPool = Some pool.

  (* THE KEEPER: PollKeep.obj_w_slots_h's hypotheses, the pool frame with
     the hole; the trajectory, lid and collision clauses read no flags *)
  Theorem obj_w_holeM : forall bm,
    (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol ge id = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (OW.surf_obj_ok ge pool m -> OW.cls_surf_at ge pool m m -> OW.surf_obj_ok ge pool m') ->
    (OW.cls_surf_at ge pool m m -> OW.cls_surf_at ge pool m' m) ->
    (OW.ctr_s_ok ge m -> OW.ctr_s_ok ge m') ->
    (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
       Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
    (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol ge s = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (forall la rs, Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
       OW.rings m pool la = Some rs -> In k0 (concat rs)) ->
    (* FLG (2026-12-25): oFlags is not in SPW *)
    (OW.flg_at ge pool m k0 -> OW.flg_at ge pool m' k0) ->
    (* 2026-12-28 (P14): nor oTimer, which obj_w reads of a water splash *)
    (OW.runs ge pool m k0 OW.WSPL = true ->
       Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_TIMER) = Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_TIMER)) ->
    OW.obj_w ge bm m -> OW.obj_w ge bm m'.
  Proof.
    intros bm K KS KS2 KC Kbm KSc Hin0 HFl HTm
      (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    assert (Kl := K object_list_processor._gObjectListArray la ltac:(iow) ltac:(vm_compute; reflexivity) S2).
    assert (Kf := K object_list_processor._gFreeObjectList fl ltac:(iow) ltac:(vm_compute; reflexivity) S3).
    assert (Kg := K object_list_processor._gObjectLists gol ltac:(iow) ltac:(vm_compute; reflexivity) S4).
    assert (Km := K object_list_processor._gMarioObject gmo ltac:(iow) ltac:(vm_compute; reflexivity) S5).
    assert (Ks := K debug._sDebugPage sdp ltac:(iow) ltac:(vm_compute; reflexivity) S6).
    assert (Kdg := K debug._gDebugInfo gdi ltac:(iow) ltac:(vm_compute; reflexivity) S7).
    exists pool, la, fl, gol, gmo, sdp, gdi, rs, fs.
    refine (conj Hpool (conj S2 (conj S3 (conj S4 (conj S5 (conj S6 (conj S7 _))))))).
    destruct C as [Cg Cr Cf Cp Cfo Cm Cs Ca Crd Cdb Cst Co Cd12 Cct Cvm Csp Cso Cco Cctr Cter Cscr Cmact Cresp Cgfx Cmsurf Cpar
                   Cmvm Canim Ccls Cdp Cnco Cmco Ctie Cpin Cc2 Cbh Cmc Cfl Cn24 Cpca Cfix].
    assert (KG : forall id, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
               forall b, Genv.find_symbol ge id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z)
      by (intros id Hin Hn b Hs; exact (K id b Hin Hn Hs)).
    pose proof (Hin0 la rs S2 Cr) as Hk0.
    assert (Tb : forall k, In k (concat rs) -> forall bh, In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> True)
      by (intros k Hk bh Hb Hi; exact (sp_ne k (proj1 Ctie k bh Hk Hb Hi))).
    assert (Mne : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k) -> True).
    { intros k Hk Lg. destruct (Cmvm k Hk Lg) as (st & _ & Es & ((b & Sb & Lc) & _)).
      apply (ne_of_runs k OW.MARIOS); [ | k6 ].
      unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is, OW.MARIOS. rewrite <- Es, Sb. apply Pos.eqb_refl. }
    constructor.
    - rewrite Kg. exact Cg.
    - rewrite (rings_dP la (PK.ld32_eq m m' la Kl)). exact Cr.
    - unfold OW.free_list in *. rewrite (PK.ld32_eq m m' fl Kf).
      destruct (OW.ld32 m fl OW.O_NEXT); [ | discriminate Cf ].
      rewrite free_from_d. exact Cf.
    - exact Cp.
    - intros k Hk. assert (Nk : k <> k0).
      { intros ->. destruct Cp as (ND & _). apply NoDup_app_remove_l in ND as ND2. clear ND2.
        apply in_split in Hk0 as (l1 & l2 & E). rewrite E, <- app_assoc in ND. cbn [app] in ND.
        apply NoDup_remove_2 in ND. apply ND. apply in_or_app. right. apply in_or_app. right. exact Hk. }
      rewrite Kd by sd. exact (Cfo k Hk).
    - destruct Cm as (k & Hk & Lg & Lb & Kd').
      exists k. split; [ exact Hk | split; [ rewrite Km; exact Lg | split ] ].
      + rewrite (Kbm _ (or_introl eq_refl)). exact Lb.
      + intros j Hj Ne. exact (kind_d j (fun E => eq_ind j (OW.pin_at ge pool m) (Cpin j Hj) k0 E) (Kd' j Hj Ne)).
    - intros k Hk. exact (script_d k (Cs k Hk)).
    - intros k Hk. exact (act_d k (Tb k Hk) (Ca k Hk)).
    - intros k Hk. exact (red_d k (Tb k Hk) (Crd k Hk)).
    - destruct Cdb as (Cd1 & Cd2). split; [ rewrite Ks; exact Cd1 | ].
      apply (OW.dflags_ok_ext ge m m'); [ | exact Cd2 ]. intros b Sb.
      exact (K debug._gDebugInfoFlags b PK.dflags_in_ow ltac:(vm_compute; reflexivity) Sb _ _).
    - intros z Hz. assert (Hz' := ObjVmSwap.in4_in8 z Hz).
      rewrite (Kbm z (or_intror Hz')). exact (Cst z Hz).
    - destruct Co as (b & Sb & L). exists b. split; [ exact Sb | ].
      intros j Hj. rewrite (K object_list_processor._sObjectListUpdateOrder b ltac:(iow) ltac:(vm_compute; reflexivity) Sb). exact (L j Hj).
    - intros k Hk. exact (script12_d k (Cd12 k Hk)).
    - destruct Cct as (b & Sb & L). exists b. split; [ exact Sb | ].
      intros j id Hj. rewrite (K behavior_script._BehaviorCmdTable b ltac:(iow) ltac:(vm_compute; reflexivity) Sb). exact (L j id Hj).
    - intros k Hk. exact (vm_d k (Cvm k Hk)).
    - destruct Csp as (P & no & so & HP & G1 & G2 & G3 & G4 & G5). exists P, no, so. split; [ exact HP | ].
      assert (Kc : forall id, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
                 forall ch v, OW.gcell ge id ch v m -> OW.gcell ge id ch v m')
        by (intros id Hin Hn ch v; apply (PK.gcell_K m m'); exact (KG id Hin Hn)).
      split; [ | split; [ | split; [ | split ] ] ];
        (apply Kc; [ iow | vm_compute; reflexivity | assumption ]).
    - exact (KS Cso (proj2 Ccls)).
    - destruct Cco as (C1 & C2).
      assert (Ef : forall id, filter (OW.is_bhv_b ge pool m' id) (concat rs) = filter (OW.is_bhv_b ge pool m id) (concat rs))
        by (intros id; apply filter_ext; intros k; exact (is_bhv_b_d id k)).
      split; [ rewrite Ef; exact C1 | rewrite Ef; exact C2 ].
    - exact (KC Cctr).
    - destruct Cter as (T1 & T2 & T3 & T4 & T5 & T6).
      assert (Kme : forall id l, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
                 OW.mesh_ok ge id l m -> OW.mesh_ok ge id l m').
      { intros id l Hin Hn (b & Hs & L). exists b. split; [ exact Hs | ].
        intros j x Hj. rewrite (KG id Hin Hn b Hs). exact (L j x Hj). }
      split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
      + intros i k Hk. rewrite sdyn_d. exact (T1 i k Hk).
      + intros i k Hi Hk. rewrite !runs_d. exact (T2 i k Hi Hk).
      + rewrite (map_ext _ _ sdyn_d). exact T3.
      + intros k Hk. exact (coll_set_d k (T4 k Hk)).
      + apply Kme; [ iow | vm_compute; reflexivity | exact T5 ].
      + apply Kme; [ iow | vm_compute; reflexivity | exact T6 ].
    - exact (OW.scr_ok_ext ge m m' (fun s b H => KSc s b (in_or_app _ _ _ (or_introl H))) Cscr).
    - (* Mario's flags, command and stack: Mario's slot runs bhvMario, so it is not k0 *)
      intros k Hk Lg. rewrite Km in Lg.
      destruct (Cmact k Hk Lg) as ((f & Lf & Ef) & (b & Sb & (o & Lc) & Lst)).
      assert (Nk : True).
      { apply (ne_of_runs k OW.MARIOS); [ | k6 ].
        unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is, OW.MARIOS. rewrite Sb. apply Pos.eqb_refl. }
      split; [ exact (act_f k _ (ex_intro _ f (conj Lf Ef))) | exists b; split; [ exact Sb | split ] ].
      + exists o. rewrite Kd by sd. exact Lc.
      + intros d n Ld Hn. rewrite Kd in Ld by sd.
        pose proof (Lst d n Ld Hn) as Hs. rewrite <- !Z.add_assoc in Hs |- *.
        rewrite !Kd by sd. exact Hs.
    - intros j Hj. destruct (Cresp j Hj) as (t & Lt & R1 & R2). exists t.
      split; [ rewrite Kd by sd; exact Lt | split ].
      + intros Et. destruct (R1 Et) as (b & o & Lr & Hor). exists b, o.
        split; [ rewrite Kd by sd; exact Lr | ].
        destruct Hor as [Hor | (no & Hg & Hin)]; [ left; exact Hor | right; exists no; split; [ | exact Hin ] ].
        apply (PK.gcell_K m m'); [ | exact Hg ].
        apply (KG surface_load._sSurfaceNodePool); [ iow | vm_compute; reflexivity ].
      + intros Et. destruct (R2 Et) as (b & o & Lr & Hor). exists b, o.
        rewrite Kd by sd. exact (conj Lr Hor).
    - intros bpg Hbpg. destruct (Cgfx bpg Hbpg) as (G1 & G2).
      assert (Kb := KG area._gObjParentGraphNode ltac:(iow) ltac:(vm_compute; reflexivity) bpg Hbpg).
      split.
      + intros k Hk. destruct (G1 k Hk) as (P1 & P2 & P3).
        unfold OW.G_PAR, OW.G_PREV, OW.G_NEXT in *. rewrite !Kd by sd. exact (conj P1 (conj P2 P3)).
      + rewrite !Kb. exact G2.
    - intros z v Hz L. assert (Hz' := ObjVmSwap.msurf_in8 z Hz).
      rewrite (Kbm z (or_intror Hz')) in L.
      destruct (Cmsurf z v Hz L) as [E | (b & o & E & Hs)]; [ left; exact E | right ].
      exists b, o. split; [ exact E | ]. intros P so (s & Ss & Ls). apply (Hs P so). exists s. split; [ exact Ss | ].
      rewrite <- Ls. symmetry.
      apply (KG surface_load._sSurfacePool); [ iow | vm_compute; reflexivity | exact Ss ].
    - destruct Cpar as (P1 & P2). split.
      + intros k Hk. unfold OW.O_PARENT in *. rewrite Kd by sd. exact (P1 k Hk).
      + intros k id Hk Hid Hr. rewrite runs_d in Hr. unfold OW.O_PARENT in *. rewrite Kd by sd.
        exact (P2 k id Hk Hid Hr).
    - intros k Hk Lg. rewrite Km in Lg. destruct (Cmvm k Hk Lg) as (st & Hin & Hs & V).
      exists st. exact (conj Hin (conj Hs (vm_at_d k st Hin V))).
    - apply (OW.anim_ok_ext ge m m'); [ | exact Canim ].
      intros t b Ht Hs. destruct (PK.anim_in_ow t Ht) as (H1 & H2). exact (KG t H1 H2 b Hs).
    - destruct Ccls as (T1 & T2). split.
      + intros k t Hk L Ht. destruct (old_ty k t L) as [L0 | (-> & R)]; [ exact (sp_vm_d k (T1 k t Hk L0 Ht)) | ].
        apply sp_vm_d. destruct (Cvm k0 Hk0) as (st & Hst & (b & Sb & Lc) & V). exists st. split; [ exact Hst | split; [ | exact (conj (ex_intro _ b (conj Sb Lc)) V) ] ].
        assert (Es : v_s st = OW.POLES).
        { apply (fun R' => one_run _ _ R' R). unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is. rewrite Sb. apply Pos.eqb_refl. }
        rewrite Es. exact poles_sp.
      + apply (ObjVmSwap.cls_surf_mv ge pool m' m m' sp_vm_d). exact (KS2 T2).
    - apply (OW.dp_ok_ext ge m m'); [ | exact Cdp ].
      intros p b Hp Hs.
      assert (A : forallb (fun t => existsb (Pos.eqb t) PK.ow_ids && negb (existsb (Pos.eqb t) PK.ow_xc)) OW.dparams = true)
        by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) A p Hp) as E. apply andb_prop in E as [E1 E2].
      apply existsb_exists in E1 as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
      exact (KG p Hx (proj1 (negb_true_iff _) E2) b Hs).
    - (* numCollidedObjs (118): off the hole *)
      intros k Hk. destruct (Cnco k Hk) as (n0 & Ln & Rn). exists n0.
      rewrite Kd by sd. exact (conj Ln Rn).
    - (* Mario's collidedObjs (120..136): off the hole *)
      intros k Hk Lg i Hi. rewrite Km in Lg. pose proof (Mne k Hk Lg) as Nk. destruct (Cmco k Hk Lg i Hi) as (v1 & Lv & Sv).
      exists v1. rewrite <- !Z.add_assoc in Lv |- *. rewrite Kd by sd. exact (conj Lv Sv).
    - destruct Ctie as (T1 & T3). split.
      + intros k bh Hk Hb Hi. exact (sp_vm_d k (T1 k bh Hk Hb (is_bhv_d' k bh Hi))).
      + intros a La Ha. rewrite (Kbm 12 ltac:(right; cbn [In]; repeat (first [ left; reflexivity | right ]))) in La.
        destruct (T3 a La Ha) as (k & Rk & Lu & Sk & Ik & Pk). exists k. split; [ exact Rk | split; [ | split; [ | split; [ exact Ik | ] ] ] ].
        * erewrite Kbm; [ exact Lu | right; cbn [In]; repeat (first [ left; reflexivity | right ]) ].
        * exact (sp_vm_d k Sk).
        * exact (OW.pc_run_ext ge pool m m' k (fun id _ => runs_d k id) Pk).
    - intros k Hk. exact (pin_d k (Cpin k Hk)).
    - (* coin #2 (ACTIVE, runs bhvRedCoin: not k0), the count (drops), the
         tie, the hidden star (ACTIVE, runs bhvHiddenRedCoinStar: not k0) *)
      apply (OW.coin2_ok_ext ge pool m m' rs rs); [ | | | | exact Cc2 ].
      4: { apply (OW.hsl_ok_ext ge pool m m' rs rs).
           - intros j Hj Cj. split; [ exact Hj | ].
             assert (Nj : True) by (exact (ne_of_runs j OW.HSTARS (proj1 Cj) ltac:(k6))).
             destruct Cj as (Rj & (b0 & Hb0 & B0) & (Px & Py & Pz) & Fj).
             split; [ rewrite runs_d; exact Rj | split; [ exists b0; rewrite Kd by sd; exact (conj Hb0 B0) | ] ].
             split; [ unfold OW.can_pos; rewrite !Kd by sd; exact (conj Px (conj Py Pz)) | exact (act_f j _ Fj) ].
           - apply (OW.hs_tie_same ge pool m m' rs).
             + intros j. apply runs_d.
             + intros j _. apply Kd; sd. }
      3: { apply (OW.rc_tie_ext ge pool m m' rs rs). intros j Hj.
           split; [ exact Hj | split; [ apply runs_d | split; [ apply Kd; sd | exact (fun H => H) ] ] ]. }
      2: { exact (rcount_d rs). }
      intros c Hc Cc. split; [ exact Hc | ]. exact (coin2_at_d c Cc).
    - (* BHV (2026-12-24): oBehavior, field 524 *)
      apply (OW.bhv_w_ext ge pool m m' rs rs); [ | | exact Cbh ].
      + intros j Hj. split; [ exact Hj | apply Kd; sd ].
      + intros s b Hin Hs. exact (KSc s b (in_or_app _ _ _ (or_intror Hin)) Hs Mint32 0).
    - (* MC2 (2026-12-24): the list cells, the scripts and a red coin's position *)
      apply (OW.mc2_keep ge pool gmo m m' (Km Mint32 0)); [ | | | exact Cmc ].
      + intros k i j Hk Lg Hi Hn _ L. pose proof (Mne k Hk Lg) as Nk. left.
        split; [ exact (OW.coll_in_eq pool m m' k i ltac:(unfold OW.O_NCOLL; apply Kd; sd) Hn) | ].
        rewrite <- !Z.add_assoc in L |- *. rewrite Kd in L by sd. exact L.
      + intros j s0 _ Es R. rewrite (runs_d j s0) in R.
        split; [ exact R | apply Kd; sd ].
      + (* bit 0 of activeFlags (fb_d) *)
        intros j _ T (f & Lf & Ef). split.
        { destruct T as (t & L & Ht). destruct (old_ty j t L) as [L0 | (-> & R)]; [ exists t; exact (conj L0 Ht) | exfalso ].
          destruct (act_f k0 _ (Cpca k0 Hk0 (or_introl R))) as (f' & Lf' & Ef'). rewrite Lf in Lf'. injection Lf' as <-. rewrite Ef in Ef'. discriminate Ef'. }
        pose proof (fb_d j) as H. unfold fb0 in H. rewrite Lf in H.
        destruct (Mem.load Mint16signed m pool (j * OW.OSZ + OW.O_FLAGS)) as [[| f' | | | |] |] eqn:L'; try discriminate H.
        exists f'. split; [ exact L' | ]. assert (H' : Int.and f Int.one = Int.and f' Int.one) by congruence.
        rewrite <- H'. exact Ef.
    - (* FLG (2026-12-25) *)
      intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact (HFl (Cfl k0 Hk)) | ].
      apply (OW.flg_at_ext ge pool m m' k); [ | apply Kd; unfold OW.O_OFLAGS; sd | intros sv Hsv Rv; split; apply Kd; sd | exact (Cfl k Hk) ].
      intros s _ R. rewrite (runs_d k s) in R. exact R.
    - (* NODE24 (2026-12-26): bytes 0-1 *)
      apply (OW.node24_ext pool m m'); [ | exact Cn24 ]. intros k _. apply Kd; sd.
    - (* PCA (2026-12-27): the scripts, and bit 0 of activeFlags (act_f) *)
      intros k Hk P. apply (act_f k _). apply (Cpca k Hk).
      exact (OW.pc_run_ext ge pool m' m k (fun id _ => eq_sym (runs_d k id)) P).
    - (* FIX (2026-12-28): the scripts, the angle velocities, oBehavior, the parent, the scale *)
      apply (OW.fix_ext ge pool m m' rs); [ | | | | | | exact Cfix ].
      + intros k id _. apply runs_d.
      + intros k _ a Ha. rewrite <- !Z.add_assoc. apply Kd; unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; sd.
      + intros k. apply Kd; sd.
      + intros k. apply Kd; sd.
      + intros k _. unfold OW.O_SCALEY. apply Kd; sd.
      + intros k _ (F1 & F2). split.
        * intros s Hs Ns R. rewrite runs_d in R. destruct (F1 s Hs Ns R) as (f & Lf & E). exists f. split; [ | exact E ].
          rewrite <- Lf. apply Kd; sd.
        * intros R. rewrite runs_d in R. destruct (F2 R) as [L | (L & b & Lc)]; [ left; rewrite <- L; apply Kd; sd | right ].
          split; [ | exists b; rewrite <- Lc; apply Kd; sd ]. rewrite <- L.
          destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact (HTm R) | apply Kd; sd ].
  Qed.

  Theorem obj_w_holeP : forall bm,
    (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol ge id = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (OW.surf_obj_ok ge pool m -> OW.cls_surf_at ge pool m m -> OW.surf_obj_ok ge pool m') ->
    (forall mv, OW.cls_surf_at ge pool m mv -> OW.cls_surf_at ge pool m' mv) ->
    (OW.ctr_s_ok ge m -> OW.ctr_s_ok ge m') ->
    (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
       Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
    (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol ge s = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (forall la rs, Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
       OW.rings m pool la = Some rs -> In k0 (concat rs)) ->
    (* FLG (2026-12-25): oFlags is not in SPW *)
    (OW.flg_at ge pool m k0 -> OW.flg_at ge pool m' k0) ->
    (* 2026-12-28 (P14): nor oTimer, which obj_w reads of a water splash *)
    (OW.runs ge pool m k0 OW.WSPL = true ->
       Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_TIMER) = Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_TIMER)) ->
    OW.obj_w ge bm m -> OW.obj_w ge bm m'.
  Proof.
    intros bm K KS KS2. exact (obj_w_holeM bm K KS (KS2 m)).
  Qed.
End OWH.

Theorem obj_w_hole : forall m m' ge pool k0,
  (forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> (k <> k0 \/ SPW off (off + size_chunk ch)) ->
     Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off)) ->
  (OW.can_traj ge pool m k0 -> OW.can_traj ge pool m' k0) -> fb0 m' pool (k0 * OW.OSZ) = fb0 m pool (k0 * OW.OSZ) ->
  Genv.find_symbol ge object_list_processor._gObjectPool = Some pool -> forall bm,
    (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol ge id = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (OW.surf_obj_ok ge pool m -> OW.cls_surf_at ge pool m m -> OW.surf_obj_ok ge pool m') ->
    (forall mv, OW.cls_surf_at ge pool m mv -> OW.cls_surf_at ge pool m' mv) ->
    (OW.ctr_s_ok ge m -> OW.ctr_s_ok ge m') ->
    (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
       Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
    (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol ge s = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (forall la rs, Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
       OW.rings m pool la = Some rs -> In k0 (concat rs)) ->
    (* FLG (2026-12-25): oFlags is not in SPW *)
    (OW.flg_at ge pool m k0 -> OW.flg_at ge pool m' k0) ->
    (* 2026-12-28 (P14): nor oTimer, which obj_w reads of a water splash *)
    (OW.runs ge pool m k0 OW.WSPL = true ->
       Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_TIMER) = Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_TIMER)) ->
    OW.obj_w ge bm m -> OW.obj_w ge bm m'.
Proof.
  intros m m' ge pool k0 Kd KT KF Hp bm. refine (obj_w_holeP m m' ge pool k0 _ _ KT KF Hp bm).
  - intros ch k off A B [N | C]; [ exact (Kd ch k off A B (or_introl N)) | exact (Kd ch k off A B (or_intror (SPW0_in _ _ C))) ].
  - left. intros ch off A B C. exact (Kd ch k0 off A B (or_intror C)).
Qed.
Lemma rings_d : forall m m' pool k0,
  (forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> (k <> k0 \/ SPW off (off + size_chunk ch)) ->
     Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off)) ->
  forall la, (forall z, OW.ld32 m' la z = OW.ld32 m la z) -> OW.rings m' pool la = OW.rings m pool la.
Proof.
  intros m m' pool k0 Kd. apply (rings_dP m m' pool k0).
  intros ch k off A B [N | C]; [ exact (Kd ch k off A B (or_introl N)) | exact (Kd ch k off A B (or_intror (SPW0_in _ _ C))) ].
Qed.
