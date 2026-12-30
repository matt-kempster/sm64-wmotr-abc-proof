(* BuddyPhi.v -- PhiW (RenderKeep.phiw) across a change of Mario's flags, action, prevAction, actionState / Timer / Arg and     *)
(* usedObj only, when he reads a dialog after it (set_mario_npc_dialog).  RenderKeep.k_all_lvl wants all of these but the       *)
(* flags kept.  mario_cells makes the memory between: the memory after, with Mario's old state (MarioSplice.splice).            *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight Clightdefs Memory Maps Globalenvs.
From SM64.Generated Require level_update mario object_list_processor.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import PermTab.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit NoAActions.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep.
From SM64.Proofs.WMotRRequiresA Require RegRange AnimKeep MarioSplice StHole ObjExit BhvStep LidHold.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Notation RD := (Int.repr LidHold.A_READ).
(* the cells a talk writes *)
Definition tkc (z : Z) : Prop := 4 <= z < 8 \/ 12 <= z < 20 \/ 24 <= z < 32 \/ 128 <= z < 132.

Section PHI.
Variable lp : Clight.program.
Variable bm : block.
Notation G := (lp_ge lp).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables m m2 : mem.
Hypothesis LO : forall ch b z, b <> bm -> Mem.load ch m2 b z = Mem.load ch m b z.
Hypothesis LMd : forall ch z, (forall i, z <= i < z + size_chunk ch -> ~ tkc i) -> Mem.load ch m2 bm z = Mem.load ch m bm z.
Hypothesis KPm : KP m m2.
Hypothesis CL : forall g, closed_by g m -> exists g', (forall b, g b <> None -> g' b <> None) /\ closed_by g' m2.
Hypothesis A0 : Mem.load Mint32 m bm 12 = Some (Vint (Int.repr LidHold.A_WAIT)) \/ Mem.load Mint32 m bm 12 = Some (Vint RD).
Hypothesis A2 : Mem.load Mint32 m2 bm 12 = Some (Vint RD).
Hypothesis S2 : exists s, Mem.load Mint16unsigned m2 bm 24 = Some (Vint s).
Hypothesis T2 : exists t, Mem.load Mint16unsigned m2 bm 26 = Some (Vint t).
Lemma Hperm : forall b o k p, Plt b (Mem.nextblock m) -> Mem.perm m b o k p -> Mem.perm m2 b o k p.
Proof. intros b o k p V H. exact (proj1 (proj2 KPm b o k p V) H). Qed.
Ltac offt := unfold OFS_ACTION, OFS_ASTATE, OFS_ATIMER, OFS_POSY, OFS_VELY, OFS_FLOORH, OFS_MARIOOBJ,
               FFW_OBJ, FFW_ANIM, FFW_AREA, FFW_CTL, FFW_PCS, FFW_BODY, FFW_FLOOR, FFW_WALL, FFW_CEIL,
               WALL_OFF, CEIL_OFF, FLOOR_OFF, HELD_OFF, RIDDEN_OFF, QSD_OFF, MARIOOBJ_OFF, tkc in *;
             try unfold Mptr in *; cbv [Archi.ptr64] in *; cbn [size_chunk] in *; intros; lia.
Tactic Notation "crd" constr(a) := idtac; repeat match goal with |- context [Int.eq a ?x] => let e := eval vm_compute in (Int.eq a x) in change (Int.eq a x) with e; cbn [andb orb]; cbv iota end;
  repeat match goal with |- context [?f a] => match f with is_air => idtac | is_pend => idtac end; let e := eval vm_compute in (f a) in change (f a) with e; cbv iota end; reflexivity.
Lemma not_used : ~ In (Int.unsigned RD) used_acts.
Proof. intros H. assert (E : existsb (Z.eqb (Int.unsigned RD)) used_acts = true) by (apply existsb_exists; exists (Int.unsigned RD); split; [ exact H | apply Z.eqb_refl ]). vm_compute in E. discriminate E. Qed.

Section PH.
Hypothesis Hf : ffw G bm m.
Lemma Hmb : forall mb mo, Mem.load Mint32 m bm 136 = Some (Vptr mb mo) -> mb <> bm.
Proof.
  intros mb mo L. destruct Hf as (_ & (d & F) & _). pose proof (ff_Lo _ _ _ _ F) as Lo. unfold FFW_OBJ in Lo. rewrite Lo in L.
  injection L as <- _. exact (ff_D1 _ _ _ _ F).
Qed.
Lemma t_hi : height_invariant bm R_noA m -> height_invariant bm R_noA m2.
Proof.
  intros (A & c & (H1 & H2 & H3 & H4 & H5 & H6 & bo & oo & H7 & H8) & Hb). destruct S2 as (s & Ls). destruct T2 as (t & Lt).
  split; [ intros v L; rewrite A2 in L; injection L as <-; unfold R_noA | ].
  { assert (E : existsb (Z.eqb (Int.unsigned RD)) R_noA_list = true) by (vm_compute; reflexivity).
    apply existsb_exists in E as (x & I & E). apply Z.eqb_eq in E. rewrite E. exact I. }
  exists {| c_action := RD; c_state := s; c_timer := t; c_posy := c_posy c; c_vely := c_vely c; c_floorh := c_floorh c; c_gfxy := c_gfxy c |}. split.
  - unfold read_cells. cbn [c_action c_state c_timer c_posy c_vely c_floorh c_gfxy].
    split; [ exact A2 | split; [ exact Ls | split; [ exact Lt | ] ] ]. rewrite !LMd by offt.
    split; [ exact H4 | split; [ exact H5 | split; [ exact H6 | ] ] ]. exists bo, oo. split; [ exact H7 | ].
    rewrite (LO _ _ _ (Hmb _ _ H7)). exact H8.
  - destruct Hb as (R & B1 & B2 & _).
    (* both are ground actions: the same credit *)
    assert (C0 : forall st tm v, credit RD st tm v = PHI_A) by (intros st tm v; unfold credit, roll_prep; crd (Int.repr LidHold.A_READ)).
    assert (C1 : forall st tm v, credit (Int.repr LidHold.A_WAIT) st tm v = PHI_A) by (intros st tm v; unfold credit, roll_prep; crd (Int.repr LidHold.A_WAIT)).
    assert (C : credit_of c = PHI_A).
    { unfold credit_of. destruct A0 as [L | L]; unfold OFS_ACTION in H1; rewrite L in H1; injection H1 as <-; [ apply C1 | apply C0 ]. }
    rewrite C in B1, B2. split; [ exact R | ]. unfold credit_of. cbn [c_action c_state c_timer c_posy c_vely c_floorh c_gfxy]. rewrite C0.
    split; [ lra | split; [ lra | ] ].
    split; [ intros E; vm_compute in E; discriminate E | split; [ intros E; vm_compute in E; discriminate E | split; [ intros E; vm_compute in E; discriminate E | intros E; vm_compute in E; discriminate E ] ] ].
Qed.
Lemma surf_k : forall sv, (forall sb so, sv = Vptr sb so -> sb <> bm) -> surface_ok m sv -> surface_ok m2 sv.
Proof.
  intros sv Hn [Hz | (x & o & t & -> & Hl & Hin)]; [ left; exact Hz | right ].
  exists x, o, t. rewrite (LO _ _ _ (Hn x o eq_refl)). exact (conj eq_refl (conj Hl Hin)).
Qed.
Lemma coll_k : forall cv, (forall cb co, cv = Vptr cb co -> cb <> bm) -> coll_obj_ok m cv -> coll_obj_ok m2 cv.
Proof.
  intros cv Hn (x & o & t & -> & Hl & Hin & Hp & Hcn). pose proof (Hn x o eq_refl) as M.
  exists x, o, t. split; [ reflexivity | ]. rewrite (LO _ _ _ M). split; [ exact Hl | ]. split; [ exact Hin | ]. split.
  - intros Ht. destruct (Hp Ht) as (base & top & Hb & K1 & K2 & K3). exists base, top. rewrite !(LO _ x _ M). tauto.
  - intros Ht. destruct (Hcn Ht) as (y & Hy & K1). exists y. rewrite (LO _ x _ M). tauto.
Qed.
Lemma t_ww : wmotr_world bm m -> wmotr_world bm m2.
Proof.
  intros (W1 & W2 & W3 & W4 & W5 & W6 & (mb & mo & s & n & L1 & L2 & L3 & L4 & L5 & L6)).
  pose proof Hf as (_ & (d & F) & _). pose proof (Hmb _ _ L1) as Nmb.
  split; [ exact W1 | split; [ exact W2 | split; [ | split; [ | split; [ | split ] ] ] ] ].
  - intros v L. rewrite LMd in L by offt. apply (surf_k v); [ | exact (W3 v L) ].
    intros sb so -> ->. change FLOOR_OFF with FFW_FLOOR in L.
    pose proof (ff_Spl _ _ _ _ F bm so L) as P. pose proof (Genv.genv_symb_range _ _ Hbm) as Q. unfold Plt, Ple in *. lia.
  - rewrite LMd by offt. exact W4.
  - rewrite LMd by offt. exact W5.
  - rewrite LMd by offt. exact W6.
  - exists mb, mo, s, n. rewrite LMd by offt. rewrite !(LO _ mb _ Nmb).
    split; [ exact L1 | split; [ exact L2 | split; [ exact L3 | split; [ exact L4 | split; [ exact L5 | ] ] ] ] ].
    intros j v Hj L. rewrite (LO _ _ _ Nmb) in L. apply (coll_k v); [ | exact (L6 j v Hj L) ].
    intros cb co ->. pose proof (ff_Lo _ _ _ _ F) as Lo. unfold FFW_OBJ in Lo. unfold MARIOOBJ_OFF in L1. rewrite Lo in L1. injection L1 as Eb Eo.
    subst mb mo. assert (Hj4 : 0 <= j < 4) by lia. change COLL_OFF with FFW_COLL in L. rewrite (ff_Co _ _ _ _ F j cb co Hj4 L). exact Nmb.
Qed.
Lemma t_ma : mobj_apart bm m -> mobj_apart bm m2.
Proof.
  intros A mb mo L. rewrite LMd in L by offt. destruct (A mb mo L) as (B1 & B2 & B3). split; [ exact B1 | split ].
  - intros off sb so Hoff L2. rewrite LMd in L2; [ exact (B2 off sb so Hoff L2) | ]. cbn [In] in Hoff. offt.
  - intros j cb co Hj L2. rewrite (LO _ _ _ (Hmb mb mo L)) in L2. exact (B3 j cb co Hj L2).
Qed.
Lemma t_lw : lvl_w G m -> lvl_w G m2.
Proof.
  intros LW. apply (lvl_w_unch G m m2); [ | | exact LW ].
  - intros b ch z Hb. apply LO. exact (lvl_rd_not_sym G m b _ bm LW (or_introl Hb) Hbm ltac:(vm_compute; reflexivity)).
  - intros ab Hs z _. apply LO. exact (AnimKeep.symne_ids G _ _ _ _ Hs Hbm eq_refl).
Qed.
Lemma kr : forall d, RegRange.keepR (ff_rl_of bm d) m m2.
Proof. intros d ch b z _ Nr. apply LO. exact (ffw_roff_bm bm d _ _ _ Nr). Qed.
Lemma t_ffw : ffw G bm m2.
Proof.
  destruct Hf as (Hgn & (d & F) & FD). destruct (CL _ (ff_HC _ _ _ _ F)) as (g' & Hg & HC').
  assert (Nbo : fw_bo d <> bm) by exact (ff_D1 _ _ _ _ F).
  assert (Nab : fw_ab d <> bm) by exact (AnimKeep.symne_ids G _ _ _ _ (ff_S5 _ _ _ _ F) Hbm eq_refl).
  apply (ffw_keep_off G bm m m2 d g' Hgn F FD (proj1 KPm) Hperm (kr d) Hg HC').
  intros ch b z [[(-> & I) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | (-> & _)]]]]] | (-> & I)]; try (apply LO; assumption); apply LMd;
    unfold ffw_bm_cells, ffw_surf_cells in I; cbn [In] in I; repeat (destruct I as [I | I]; [ injection I as <- <-; offt | ]); destruct I.
Qed.
Lemma t_aw : AnimWorld.anim_w G bm m -> AnimWorld.anim_w G bm m2.
Proof.
  intros AW. pose proof Hf as (_ & (d & F) & _).
  assert (Nab : fw_ab d <> bm) by exact (AnimKeep.symne_ids G _ _ _ _ (ff_S5 _ _ _ _ F) Hbm eq_refl).
  apply (AnimKeep.anim_w_keep G bm m m2 d F AW (proj1 KPm) Hperm (kr d));
    [ apply LMd; offt | exact (LO _ _ _ Nab) | exact (LO _ _ _ Nab) | apply LMd; offt | apply LMd; offt | ].
  left. intros a La. rewrite A2 in La. injection La as <-. exact (AnimKeep.not_used_not_anim _ not_used).
Qed.
End PH.
Theorem talk_phiw : phiw lp bm m -> phiw lp bm m2.
Proof.
  intros (Hh & Hw & Hmo & Hf & Hu & Haw & Hl).
  exact (conj (t_hi Hf Hh) (conj (t_ww Hf Hw) (conj (t_ma Hf Hmo) (conj (t_ffw Hf) (conj (used_ok_other bm m2 _ A2 not_used) (conj (t_aw Hf Haw) (t_lw Hl))))))).
Qed.
End PHI.
