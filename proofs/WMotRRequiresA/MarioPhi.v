(* MarioPhi.v -- mem_ok, PhiW and the A gate across a change of Mario's own slot that writes only the cells of the raw word, the copy and *)
(* the script (stages 2 to 4 of docs/mario-turn-plan.md).  The source need not have obj_w. *)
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
From SM64.Proofs.WMotRRequiresA Require SurfXf SpawnNv.
From SM64.Proofs Require SpawnBodies.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Set Default Timeout 120.

Section MK.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Notation u := Ptrofs.unsigned.
  Variables (bm : block) (m m' : mem) (mb : block) (mo : ptrofs).
  (* bytes [z, e) of mb miss the cells the raw word, the copy and the script write in Mario's slot *)
  Definition NW (z e : Z) : Prop := (e <= u mo + 160 \/ u mo + 184 <= z) /\ (e <= u mo + 196 \/ u mo + 220 <= z)
    /\ (e <= u mo + 244 \/ u mo + 248 <= z) /\ (e <= u mo + 276 \/ u mo + 288 <= z) /\ (e <= u mo + 460 \/ u mo + 502 <= z).
  Hypothesis Lmo : Mem.load Mint32 m bm 136 = Some (Vptr mb mo).
  Hypothesis Bmb : bm <> mb.
  Hypothesis NB : Ple (Mem.nextblock m) (Mem.nextblock m').
  Hypothesis PM : forall b o k p, Plt b (Mem.nextblock m) -> Mem.perm m b o k p -> Mem.perm m' b o k p.
  Hypothesis LD : forall ch b z, (b <> mb \/ NW z (z + size_chunk ch)) ->
    Mem.load ch m' b z = Mem.load ch m b z.
  Hypothesis CL : forall gp, closed_by gp m -> gp mb <> None ->
    (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m'.
  Hypothesis HH : ffw_hh m' mb mo.
  Lemma mLm : forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z.
  Proof. intros ch z. apply LD. left. exact Bmb. Qed.

  Lemma mLo : forall ch z, NW z (z + size_chunk ch) ->
    Mem.load ch m' mb z = Mem.load ch m mb z.
  Proof. intros ch z H. apply LD. right. exact H. Qed.

  Lemma mLb : forall ch b z, b <> mb -> Mem.load ch m' b z = Mem.load ch m b z.
  Proof. intros ch b z H. apply LD. left. exact H. Qed.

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
      rewrite mLo by (unfold NW; unfold OFS_GFXY; cbn [size_chunk]; lia). exact H8.
  Qed.

  Lemma m_coll : forall cb co, (cb <> mb \/ u co + OBJ_SIZE <= u mo \/ u mo + OBJ_SIZE <= u co) ->
    coll_obj_ok m (Vptr cb co) -> coll_obj_ok m' (Vptr cb co).
  Proof.
    intros cb co Hap (b & o & t & E & Lt & Hin & Hp & Hc). injection E as -> ->.
    assert (K : forall ch o', 0 <= o' -> o' + size_chunk ch <= 608 -> Mem.load ch m' b (u o + o') = Mem.load ch m b (u o + o')).
    { intros ch o' A B. destruct (eq_block b mb) as [-> | N]; [ | exact (mLb ch b _ N) ].
      apply mLo. unfold OBJ_SIZE in Hap. unfold NW. destruct Hap as [N | Hf]; [ exfalso; exact (N eq_refl) | lia ]. }
    exists b, o, t. split; [ reflexivity | ].
    split; [ rewrite K by (unfold O_INTERACT_TYPE, RAW_OFF; cbn [size_chunk]; lia); exact Lt | ].
    split; [ exact Hin | split ].
    - intros Ht. destruct (Hp Ht) as (base & top & Hi & P1 & P2 & P3). exists base, top. split; [ exact Hi | ].
      rewrite !K by (unfold O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF; cbn [size_chunk]; lia). auto.
    - intros Ht. destruct (Hc Ht) as (y & Hi & P1). exists y. split; [ exact Hi | ].
      rewrite K by (unfold O_POSY, RAW_OFF; cbn [size_chunk]; lia). exact P1.
  Qed.

  Lemma m_apart : ffw G bm m -> forall i cb co, 0 <= i < 4 -> Mem.load Mint32 m mb (u mo + COLL_OFF + 4 * i) = Some (Vptr cb co) ->
    cb = mb /\ (u co + OBJ_SIZE <= u mo \/ u mo + OBJ_SIZE <= u co).
  Proof.
    intros (_ & EX & _) i cb co Hi L. ffw_unpack EX. destruct (mobj_eq bo oo Lo) as (-> & ->).
    split; [ exact (Co i cb co Hi L) | exact (Cd i cb co Hi L) ].
  Qed.

  Lemma m_world : ffw G bm m -> wmotr_world bm m -> mobj_apart bm m -> wmotr_world bm m'.
  Proof.
    intros Hff (Hw & Hc & Hfl & Hh & Hr & Hq & Ho) Hmo.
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
      split; [rewrite mLo by (unfold NW; unfold O_INTERACT_STATUS, RAW_OFF; cbn [size_chunk]; lia); exact Ls |].
      split; [exact Hs |].
      split; [rewrite mLo by (unfold NW; unfold NUMCOLL_OFF; cbn [size_chunk]; lia); exact Ln |].
      split; [exact Hn |].
      intros i v Hi Hl2.
      rewrite mLo in Hl2 by (unfold NW, COLL_OFF; cbn [size_chunk]; lia).
      pose proof (Hall i v Hi Hl2) as Hok. pose proof Hok as (cb & co & t & -> & _).
      exact (m_coll cb co (or_intror (proj2 (m_apart Hff i cb co ltac:(lia) Hl2))) Hok).
  Qed.

  Lemma m_mobj : mobj_apart bm m -> mobj_apart bm m'.
  Proof.
    intros Hmo mb' mo' Hl. rewrite mLm in Hl. destruct (mobj_eq mb' mo' Hl) as (-> & ->).
    destruct (Hmo mb mo Hl) as (P1 & P2 & P3).
    split; [exact P1 |]. split.
    - intros off sb so Hoff Hl'. rewrite mLm in Hl'. exact (P2 off sb so Hoff Hl').
    - intros i cb co Hi Hl'. rewrite mLo in Hl' by (unfold NW, COLL_OFF; cbn [size_chunk]; lia).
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
    (* the used object: another block, or a whole Object from Mario's *)
    assert (Ku : forall ub uo, used_apart bm m ub uo -> forall ch o', 0 <= o' -> o' + size_chunk ch <= 608 ->
              Mem.load ch m' ub (u uo + o') = Mem.load ch m ub (u uo + o')).
    { intros ub uo (_ & A) ch o' H1 H2. destruct (A mb mo Lmo) as [N | F]; [ exact (mLb ch ub _ N) | ].
      unfold OBJ_SPAN in F. destruct (eq_block ub mb) as [-> | N]; [ apply mLo; unfold NW; lia | exact (mLb ch ub _ N) ]. }
    split.
    - intros Hp. destruct (U1 Hp) as (ub & uo & Lu & LPo & A & (S & PP) & V).
      destruct (PP mb mo Lmo) as (Eu & p & Lp & Fp & Rp). subst ub.
      exists mb, uo. split; [rewrite mLm; exact Lu |].
      split; [| split; [exact (Ap _ _ A) | split]].
      + destruct LPo as (base & top & Hin & Ht & P1 & P2 & P3).
        exists base, top. split; [exact Hin |]. split; [exact Ht |].
        rewrite !(Ku mb uo A) by (unfold O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF; cbn [size_chunk]; lia).
        auto.
      + split; [exact S |]. intros mb' mo' Hl. rewrite mLm in Hl. destruct (mobj_eq mb' mo' Hl) as (-> & ->).
        split; [reflexivity |]. exists p.
        rewrite mLo by (unfold NW; unfold POLEPOS_OFF, RAW_OFF; cbn [size_chunk]; lia). exact (conj Lp (conj Fp Rp)).
      + intros w Lv. rewrite mLm in Lv. exact (V w Lv).
    - intros Hcn. destruct (U2 Hcn) as (ub & uo & Lu & CO & A & (S & CP)).
      destruct (CP mb mo Lmo) as (Eu & CC). subst ub.
      exists mb, uo. split; [rewrite mLm; exact Lu |]. split; [| split; [exact (Ap _ _ A) |]].
      + destruct CO as (y & Hin & P1).
        exists y. split; [exact Hin |].
        rewrite (Ku mb uo A) by (unfold O_POSY, RAW_OFF; cbn [size_chunk]; lia). exact P1.
      + split; [exact S |]. intros mb' mo' Hl. rewrite mLm in Hl. destruct (mobj_eq mb' mo' Hl) as (-> & ->).
        split; [reflexivity |]. intros i cb co Hi Hl2.
        rewrite mLo in Hl2 by (unfold NW, COLL_OFF; cbn [size_chunk]; lia). exact (CC i cb co Hi Hl2).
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
    - apply mLo; unfold NW, FFW_THROW; cbn [size_chunk]; lia.
    - apply mLo; unfold NW, FFW_HD; cbn [size_chunk]; lia.
    - intros i cb co Hi Hl. rewrite mLo in Hl by (unfold NW, FFW_COLL; cbn [size_chunk]; lia).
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
      + exists i. rewrite mLo by (unfold NW; cbn [size_chunk]; lia). split; assumption.
      + rewrite (mLb Mint32 ab 4 Nab). exact C.
    - right. exists k. split; [exact Hk |].
      split; [rewrite (mLb Mint32 ab 4 Nab); exact A1 |].
      split; [rewrite mLo by (unfold NW; cbn [size_chunk]; lia); exact A2 |].
      split; [rewrite mLo by (unfold NW; cbn [size_chunk]; lia); exact A3 |].
      split; [rewrite mLo by (unfold NW; cbn [size_chunk]; lia); exact A4 |].
      split; [ destruct Fr as (f & Rf & L64); exists f; split;
               [ exact Rf | rewrite mLo by (unfold NW; cbn [size_chunk]; lia); exact L64 ] | ].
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

  Theorem m_all : phiw lp bm m -> phiw lp bm m'.
  Proof.
    intros (Hh & Hw & Hmo & Hf & Hu & Haw & Hl).
    split; [exact (m_hic Hh) |]. split; [exact (m_world Hf Hw Hmo) |].
    split; [exact (m_mobj Hmo) |].
    split; [exact (m_ffw Hf) |]. split; [exact (m_used Hu) |].
    split; [exact (m_anim_w Hf Haw) |]. exact (m_lvl Hf Hl).
  Qed.
End MK.

(* mem_ok, PhiW and the A gate from a to b: b's changed bytes name only blocks a's own closures hold *)
Section TR.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Notation u := Ptrofs.unsigned.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Variables (pool : block) (k0 : Z) (a b : mem).
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Rk : 0 <= k0 < OW.NSLOT.
Notation oo := (k0 * OW.OSZ).
Definition TRW : SurfXf.reg := fun x z => x = pool /\ (160 <= z - oo < 184 \/ 196 <= z - oo < 220 \/ 244 <= z - oo < 248 \/ 276 <= z - oo < 288 \/ 460 <= z - oo < 502).
Definition symsG (gp : meminj) : Prop := forall id x, Genv.find_symbol G id = Some x -> gp x <> None.
Hypothesis Ok : mem_ok_lp bm MWF a.
Hypothesis Ph : phiw lp bm a.
Hypothesis Ad : a_down_real bm a = false.
Hypothesis En : Mem.nextblock b = Mem.nextblock a.
Hypothesis R : SurfXf.fr TRW a b.
Hypothesis Ns : BhvStep.nvB SafeB a b.
Hypothesis Ng : forall gp, closed_by gp a -> symsG gp -> BhvStep.nvB (fun x => gp x <> None) a b.
Hypothesis Lo : Mem.load Mint32 a bm 136 = Some (Vptr pool (Ptrofs.repr oo)).

Lemma tr_sne : forall i j x y, Genv.find_symbol G i = Some x -> Genv.find_symbol G j = Some y -> i <> j -> x <> y.
Proof using. intros i j x y A B N ->. exact (N (Genv.genv_vars_inj G _ _ A B)). Qed.
Lemma tr_gn : Ple (Genv.genv_next G) (Mem.nextblock a).
Proof using Ph. destruct Ph as (_ & _ & _ & (H & _) & _). exact H. Qed.
Lemma tr_vp : Mem.valid_block a pool.
Proof using Ph Hp. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) tr_gn). Qed.
Lemma tr_uo : u (Ptrofs.repr oo) = oo.
Proof using Rk. clear - Rk. apply Ptrofs.unsigned_repr. unfold OW.OSZ, OW.NSLOT in *. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
Lemma tr_ld : forall ch x z, x <> pool \/ NW (Ptrofs.repr oo) z (z + size_chunk ch) -> Mem.load ch b x z = Mem.load ch a x z.
Proof using All.
  intros ch x z H. destruct (plt x (Mem.nextblock a)) as [V | V].
  - apply (SurfXf.fr_load _ _ _ _ _ _ R V). intros i Hi (E & D). destruct H as [N | H]; [ exact (N E) | ]. unfold NW in H. rewrite tr_uo in H. lia.
  - assert (N1 : Mem.load ch b x z = None) by (apply ObjExit.load_invalid; unfold Mem.valid_block; rewrite En; exact V).
    rewrite N1. symmetry. apply ObjExit.load_invalid. exact V.
Qed.
Lemma tr_s : forall id x ch z, Genv.find_symbol G id = Some x -> id <> OLP._gObjectPool -> Mem.load ch b x z = Mem.load ch a x z.
Proof using All. intros id x ch z S N. apply tr_ld. left. exact (tr_sne _ _ _ _ S Hp N). Qed.
Lemma tr_bm : forall ch z, Mem.load ch b bm z = Mem.load ch a bm z.
Proof using All. intros ch z. apply (tr_s _ _ ch z Hbm). vm_compute. discriminate. Qed.
Lemma tr_cl : forall gp, closed_by gp a -> symsG gp -> closed_by gp b.
Proof using Ng En. intros gp C S. exact (ObjExit.nvB_closed _ gp a b C (Ng gp C S) En (fun x H => H)). Qed.

Lemma tr_ok : mem_ok_lp bm MWF b.
Proof using All.
  destruct Ok as (Hv & Hnt & M).
  assert (Vb : forall x, Mem.valid_block a x -> Mem.valid_block b x) by (intros x V; unfold Mem.valid_block; rewrite En; exact V).
  split; [ exact (Vb _ Hv) | split ].
  - intros v L. rewrite tr_bm in L. exact (Hnt v L).
  - assert (Hbc_bm : bc <> bm) by (apply (tr_sne _ _ _ _ Hbc Hbm); vm_compute; discriminate).
    apply (MWF_real_transfer lp bm bc oc0 SafeB Hbc_bm a b Vb); [ | | | | exact M ].
    + intros v L. rewrite tr_bm in L. exact (mwf_real_inp lp bm bc oc0 SafeB a M v L).
    + intros ch x ofs v Hx L.
      destruct Hx as [ (-> & _) | [ -> | [ H | [ H | [ H | [ (gid & Hk & H) | H ] ] ] ] ] ].
      * rewrite tr_bm in L. exact L.
      * rewrite (tr_s _ _ _ _ Hbc) in L by (vm_compute; discriminate). exact L.
      * rewrite (tr_s _ _ _ _ H) in L by (vm_compute; discriminate). exact L.
      * rewrite (tr_s _ _ _ _ H) in L by (vm_compute; discriminate). exact L.
      * rewrite (tr_s _ _ _ _ H) in L by (vm_compute; discriminate). exact L.
      * assert (A2 : gid <> OLP._gObjectPool) by (intros ->; vm_compute in Hk; discriminate Hk).
        rewrite (tr_s _ _ _ _ H A2) in L. exact L.
      * rewrite (tr_s _ _ _ _ H) in L by (vm_compute; discriminate). exact L.
    + apply (BhvStep.closed_nvB SafeB SafeB a b Ns (fun x H => H)).
      * intros x Hb. exact (mwf_real_safe_valid lp bm bc oc0 SafeB a M x Hb).
      * intros x ofs b' o' Hb L. exact (mwf_real_chase_step lp bm bc oc0 SafeB a x ofs b' o' M Hb L).
    + apply maud_w_syms. intros ch0 id x z Hin H.
      exact (tr_s _ _ _ _ H (ltac:(apply (maud_ids_ne _ _ Hin); reflexivity))).
Qed.

Lemma tr_ad : a_down_real bm b = false.
Proof using All.
  destruct Ok as (_ & _ & HM). pose proof HM as (_ & _ & R2 & _).
  rewrite <- Ad. unfold a_down_real. rewrite (tr_bm Mptr 156).
  destruct (Mem.load Mptr a bm 156) as [v0 |] eqn:E; [ | reflexivity ].
  destruct v0; try reflexivity. destruct (R2 _ _ eq_refl) as (-> & _).
  rewrite (tr_s _ _ _ _ Hbc); [ reflexivity | vm_compute; discriminate ].
Qed.

Lemma tr_hh : ffw_hh b pool (Ptrofs.repr oo).
Proof using All.
  pose proof Lo as L1. destruct Ph as (_ & _ & _ & (_ & EX & _) & _). ffw_unpack EX.
  match goal with K : Mem.load Mint32 a _ _ = Some (Vptr bo _) |- _ => pose proof (eq_trans (eq_sym L1) K) as Q end.
  assert (E1 : bo = pool /\ oo = Ptrofs.repr (k0 * OW.OSZ)) by (injection Q; intros; split; congruence).
  destruct E1 as (E1 & E2). cbn [fw_bo fw_oo] in HHt. rewrite E1, E2 in HHt. destruct HHt as (h & Lh & Eh). exists h. split; [ | exact Eh ].
  rewrite tr_ld by (right; clear; unfold NW, FFW_HH; cbn [size_chunk]; lia). exact Lh.
Qed.
Lemma tr_phi : phiw lp bm b.
Proof using All.
  assert (Bp : bm <> pool) by (apply (tr_sne _ _ _ _ Hbm Hp); vm_compute; discriminate).
  refine (m_all lp bm a b pool (Ptrofs.repr oo) Lo Bp _ _ tr_ld _ _ Ph).
  - rewrite En. apply Ple_refl.
  - intros x o k p V. exact (proj2 (proj1 Ns x o k p V)).
  - intros gp C _ S. exists gp. exact (conj (fun x H => H) (tr_cl gp C S)).
  - exact tr_hh.
Qed.

Theorem tr_pobjc : OW.obj_w G bm b -> @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off b.
Proof using All.
  intros W. exact (conj tr_ok (conj tr_phi (conj tr_ad (conj I (conj (phiw_surf_apart lp bm _ b tr_phi) W))))).
Qed.
End TR.
