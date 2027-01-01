(* ======================================================================= *)
(* UmiRow (GOAL 2, 2026-12-24): NaSplit's open row for                     *)
(* update_mario_inputs, and its companion slot_row, PROVED.  They rest on  *)
(* SquishData.sq_data (every floor / ceiling hit of the loaded terrain is  *)
(* one of WMotR's own triangles), which FfWorld.ffw carries (ffw_sq).      *)
(*                                                                         *)
(* GeoSquish.umi_squish reads the real body; this file rebuilds the frame  *)
(* world (FrameSplit.fworld) around it.  The call changes                  *)
(*   - globals UG: gCameraMovementFlags, find_floor's three counters and   *)
(*     level_trigger_warp's (LtwFrame.ltw_ws);                             *)
(*   - Mario's cells UW: input, the timers, pos, floor / ceil and their    *)
(*     heights, waterLevel, ... and invincTimer;                           *)
(* and nothing else (umi_ld).  HoleX.HOLEX does the same for a call that   *)
(* leaves pos, floor, ceil and input alone; section REB is its variant for *)
(* the new floor / ceiling / input values.                                  *)
(*   umi_row      the row and the slot row (NaSplit uses it).               *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Ctypesdefs.
From SM64.Generated Require mario level_update object_list_processor area game_init camera
  audio_external surface_collision.
From SM64.Proofs Require Import AGates SymbolicLinking ActionValue ActionValueFrame RealFrameValue RealFrameLinked.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked MarioModel.LinkedTwelve.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FloorExec FfWorld ProRows BodyFrame CollSlots.
From SM64.Proofs.WMotRRequiresA Require AnimWorld AnimKeep HoleX AudioInv LtwFrame LtwAudio LsContract SfRow
  RenderAnim FloorBound FloorLow AirMatch FpWalk UmiFoot UmiSplit GeoCalls GeoSquish SquishData.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed MarioModel.OutParamSurface.
From Coq Require Reals Lra.
From SM64.Proofs.WMotRRequiresA Require Import PoolData.
Import ListNotations.
Local Open Scope Z_scope.

Definition UG : list ident := mario._gCameraMovementFlags :: ff_statics ++ LtwFrame.ltw_ws.
Definition UW : list (Z * Z) := UmiFoot.pre_cells ++ GeoSquish.WA ++ UmiFoot.suf_cells ++ [(38, 2)].

Lemma UGok : forallb (fun id => negb (existsb (Pos.eqb id) HoleX.safe_ids)
                                || existsb (Pos.eqb id) HoleX.warp_ids) UG = true.
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 1. FfWorld.ffw_rebuild for a call that leaves a new m->input: every     *)
(* other read cell kept, the new input an integer without 0x882.           *)
(* ---------------------------------------------------------------------- *)
Theorem ffw_rebuild_in : forall G bm m m' d gp' i,
  ffw_facts G bm m d ->
  Ple (Genv.genv_next G) (Mem.nextblock m') ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall b, fw_gp d b <> None -> gp' b <> None) -> closed_by gp' m' -> wptr_kept G m m' ->
  Wff G m' gp' SZ_SURFACE (ff_rl_of bm d) -> world_data G m' ->
  (forall z ch, In (z, ch) ffw_bm_cells -> z <> 2 -> Mem.load ch m' bm z = Mem.load ch m bm z) ->
  Mem.load Mint32 m' (fw_ab d) 8 = Mem.load Mint32 m (fw_ab d) 8 ->
  (forall ch z, Mem.load ch m' (fw_bo d) z = Mem.load ch m (fw_bo d) z) ->
  Mem.load Mint16unsigned m' bm 2 = Some (Vint i) -> Int.and i (Int.repr 2178) = Int.zero ->
  ffw_surf_ok G bm d m m' ->
  ffw G bm m'.
Proof.
  intros G bm m m' d gp' i F Hgn Hnb Hinc HC' WK W' FD' KM Kab KO Li' Ai' ((fl' & Lf' & Wf') & SP' & SN').
  split; [exact Hgn |]. split; [| exact FD'].
  exists (mk_ffw_wit gp' (fw_bfi d) (fw_bmiss d) (fw_bcalls d) (fw_bsin d) (fw_ab d) (fw_biom d)
            (fw_bmq d) (fw_brm d) (fw_blk d) (fw_bpc d) (fw_bsr d) (fw_bsrc d) (fw_bsms d) (fw_bbs d)
            (fw_bfa d) (fw_bo d) (fw_oo d) (fw_bt d) (fw_ot d) fl' (fw_ar d) i (fw_ctl d)).
  assert (HSx : forall id b, Genv.find_symbol G id = Some b -> gp' b <> None)
    by (intros id b Hs; apply Hinc; eapply ff_HS; [exact F | exact Hs]).
  pose proof (floor_slot_next G bm m m' WK SN') as SL'.
  pose proof (area_cur_next G bm m m' WK (KM FFW_AREA Mint32 ltac:(unfold ffw_bm_cells; cbn [In]; auto 10) ltac:(vm_compute; discriminate)) (ff_Acur _ _ _ _ F)) as AC'.
  pose proof F as F0. destruct F0.
  eapply mk_ffw_facts; ffw_simpl;
    first [ assumption | exact HC' | exact W' | exact Lf' | exact SP' | exact SL' | exact AC'
          | exact (wfl_mono _ _ _ _ Hnb Wf')
          | apply (wblk_mono _ _ _ _ _ Hnb); assumption
          | apply Hinc; assumption
          | rewrite KM by (first [ solve [unfold ffw_bm_cells; cbn [In]; auto 10] | vm_compute; discriminate ]); assumption
          | rewrite Kab; assumption
          | rewrite !KO; assumption
          | let i := fresh "i" in let cb := fresh "cb" in let co := fresh "co" in
            let Hi := fresh "Hi" in let Hl := fresh "Hl" in
            intros i cb co Hi Hl; rewrite KO in Hl;
            match goal with H : forall i' cb' co', 0 <= i' < 4 -> _ -> _ |- _ => exact (H i cb co Hi Hl) end ].
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The rebuild of the frame world.                                      *)
(* ---------------------------------------------------------------------- *)
Section REB.
Variable lp : Clight.program.
Variable bm : block.
Notation ge := (lp_ge lp).
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Notation chg := (HoleX.chg lp UG).
Notation xgl := (HoleX.xgl lp UG).

Variables (m m' : mem) (d : ffw_wit).
Hypothesis Hgn : Ple (Genv.genv_next ge) (Mem.nextblock m).
Hypothesis F : ffw_facts ge bm m d.
Hypothesis FD : world_data ge m.
Notation bo := (fw_bo d).
Notation oo := (fw_oo d).
Notation rl := (ff_rl_of bm d).

(* a world surface of m *)
Definition surf (f : val) : Prop :=
  exists b o, f = Vptr b o /\ Plt b (Mem.nextblock m) /\ Ptrofs.unsigned o + SZ_SURFACE <= Ptrofs.modulus
    /\ roff rl b (Ptrofs.unsigned o) SZ_SURFACE /\ Ple (Genv.genv_next ge) b /\ styp m b o.

Hypothesis NB : Ple (Mem.nextblock m) (Mem.nextblock m').
Hypothesis PM : forall b o k p, Mem.perm m b o k p -> Mem.perm m' b o k p.
Hypothesis LD : forall ch b z, Plt b (Mem.nextblock m) -> ~ chg b ->
  (b = bm -> GeoCalls.off UW z (size_chunk ch) = true) -> Mem.load ch m' b z = Mem.load ch m b z.
Hypothesis CLK : forall gp, closed_by gp m -> syms_mapped ge gp -> gp bm <> None ->
  exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m' /\ syms_mapped ge gp'.
Hypothesis FLn : exists f, Mem.load Mint32 m' bm 104 = Some f /\ (f = Vint Int.zero \/ surf f).
Hypothesis SLn : slot_next ge bm m m'.
Hypothesis CLn : forall sb so, Mem.load Mint32 m' bm 100 = Some (Vptr sb so) -> ~ wreg rl sb.
Hypothesis INn : exists i, Mem.load Mint16unsigned m' bm 2 = Some (Vint i) /\ Int.and i (Int.repr 2178) = Int.zero.
Hypothesis HAU : aud_w ge m'.
Hypothesis HWW : warp_w ge m'.
Hypothesis HCT : cut_w ge m'.

Lemma symv : forall id b, Genv.find_symbol ge id = Some b -> Plt b (Mem.nextblock m).
Proof. intros id b H. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ H) Hgn). Qed.
Lemma dynN : forall b, Ple (Genv.genv_next ge) b -> ~ chg b.
Proof.
  intros b P [(id & _ & Hs) | (id & _ & Hs)];
    pose proof (Genv.genv_symb_range _ _ Hs) as L; unfold Plt, Ple in *; lia.
Qed.
Lemma dyn_bm : forall b, Ple (Genv.genv_next ge) b -> b <> bm.
Proof. intros b P ->. pose proof (Genv.genv_symb_range _ _ Hbm) as L. unfold Plt, Ple in *. lia. Qed.
Lemma NCs : forall id b, Genv.find_symbol ge id = Some b ->
  existsb (Pos.eqb id) (HoleX.safe_ids) = true -> existsb (Pos.eqb id) XIDS = false ->
  existsb (Pos.eqb id) HoleX.warp_ids = false -> ~ chg b.
Proof. intros id b Hs A B C. eapply HoleX.nchg_safe; eauto. Qed.
Lemma NCbm : ~ chg bm.
Proof. refine (NCs _ _ Hbm _ _ _); vm_compute; reflexivity. Qed.
Lemma NCbo : ~ chg bo.
Proof. refine (NCs _ _ (ff_Spool _ _ _ _ F) _ _ _); vm_compute; reflexivity. Qed.
Lemma KM : forall ch z, GeoCalls.off UW z (size_chunk ch) = true -> Mem.load ch m' bm z = Mem.load ch m bm z.
Proof. intros ch z H. exact (LD ch bm z (symv _ _ Hbm) NCbm (fun _ => H)). Qed.
Lemma KO : forall ch z, Mem.load ch m' bo z = Mem.load ch m bo z.
Proof.
  intros ch z. apply (LD ch bo z (symv _ _ (ff_Spool _ _ _ _ F)) NCbo).
  intros E. exfalso. exact (ff_D1 _ _ _ _ F E).
Qed.
Lemma KS : forall id b ch z, Genv.find_symbol ge id = Some b ->
  existsb (Pos.eqb id) (HoleX.safe_ids) = true -> existsb (Pos.eqb id) XIDS = false ->
  existsb (Pos.eqb id) HoleX.warp_ids = false -> Pos.eqb id level_update._gMarioStates = false ->
  Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros id b ch z Hs A B C D. apply (LD ch b z (symv _ _ Hs) (NCs _ _ Hs A B C)).
  intros E. exfalso. exact (AnimKeep.symne_ids ge _ _ _ _ Hs Hbm D E).
Qed.
Lemma Kab : forall ch z, Mem.load ch m' (fw_ab d) z = Mem.load ch m (fw_ab d) z.
Proof. intros ch z. refine (KS _ _ ch z (ff_S5 _ _ _ _ F) _ _ _ _); vm_compute; reflexivity. Qed.

Lemma NRx : forall b z n, roff (rl ++ xgl) b z n -> b <> bm /\ ~ chg b.
Proof.
  intros b z n Hn. split.
  - intros ->. apply (wreg_off _ _ _ _ Hn). apply HoleX.hx_app_l. exists Ptrofs.zero. rewrite ffw_rregs. cbn [In]. auto.
  - intros [X | X].
    + apply (wreg_off _ _ _ _ Hn). apply HoleX.hx_app_l. exact (proj1 (xsym_ffw lp bm b m d X F)).
    + apply (wreg_off _ _ _ _ Hn). apply HoleX.hx_app_r. exact (HoleX.xgl_wreg lp UG b X).
Qed.
Lemma Hperm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p.
Proof. intros b ofs k p _ Hp. exact (PM b ofs k p Hp). Qed.
Lemma Hld : keepR (rl ++ xgl) m m'.
Proof. intros ch b z V N. destruct (NRx b _ _ N) as (A & B). exact (LD ch b z V B (fun E => False_ind _ (A E))). Qed.
Lemma W1 : Wff ge m (fw_gp d) SZ_SURFACE (rl ++ xgl).
Proof. exact (HoleX.Wff_xgl lp UG UGok m _ _ (ff_W _ _ _ _ F)). Qed.

(* the type cell of a surface *)
Lemma surf_styp : forall b o, Plt b (Mem.nextblock m) -> Ple (Genv.genv_next ge) b -> styp m b o -> styp m' b o.
Proof.
  intros b o V P (t & L & Hin). exists t. split; [| exact Hin].
  rewrite (LD Mint16signed b _ V (dynN b P) (fun E => False_ind _ (dyn_bm b P E))). exact L.
Qed.

Lemma ux_ffw : ffw ge bm m'.
Proof.
  destruct (CLK _ (ff_HC _ _ _ _ F) (ff_HS _ _ _ _ F) (ff_HM _ _ _ _ F)) as (gp' & Hinc & HC' & HS').
  pose proof (Wff_keep2 ge m m' (rl ++ xgl) NB Hperm Hld _ gp' Hinc W1) as W2.
  destruct INn as (i & Li & Ai). destruct FLn as (f & Lf & Cf).
  assert (WK : wptr_kept ge m m').
  { intros id b Hin Hs. unfold wptr_ids in Hin. cbn [In] in Hin.
    repeat (destruct Hin as [<- | Hin]; [refine (KS _ _ _ _ Hs _ _ _ _); vm_compute; reflexivity |]). destruct Hin. }
  apply (ffw_rebuild_in ge bm m m' d gp' i F (Ple_trans _ _ _ Hgn NB) NB Hinc HC' WK).
  - exact (AnimWorld.Wff_app_l ge m' gp' SZ_SURFACE rl xgl (HoleX.xgl_hd lp UG) W2).
  - exact (floor_data_keep2 ge m m' (rl ++ xgl) NB Hperm Hld _ W1 WK FD).
  - intros z ch Hin N2. apply KM. unfold ffw_bm_cells in Hin. cbn [In] in Hin.
    repeat (destruct Hin as [E | Hin]; [injection E as <- <-; first [reflexivity | exfalso; exact (N2 eq_refl)] |]).
    destruct Hin.
  - apply Kab.
  - exact KO.
  - exact Li.
  - exact Ai.
  - split; [| split].
    + exists f. split; [exact Lf |]. destruct Cf as [-> | (b & o & -> & V & R & N & _)]; [right; reflexivity | left].
      exists b, o. split; [reflexivity |]. split; [exact V |]. split; [unfold SZ_SURFACE; lia |]. exact (conj R N).
    + intros sb so Hl. change FFW_FLOOR with 104 in Hl. rewrite Lf in Hl. injection Hl as ->.
      destruct Cf as [E | (b & o & E & _ & _ & _ & P & _)]; [discriminate E |]. injection E as <- _. exact P.
    + exact SLn.
Qed.

Lemma ux_coll_obj : forall co, coll_obj_ok m (Vptr bo co) -> coll_obj_ok m' (Vptr bo co).
Proof.
  intros co (b & o & t & E & Lt & Hin & Hp & Hc). injection E as <- <-.
  exists bo, co, t. split; [reflexivity |]. split; [rewrite KO; exact Lt |]. split; [exact Hin |]. split.
  - intros Ht. destruct (Hp Ht) as (base & top & Hi & P1 & P2 & P3).
    exists base, top. split; [exact Hi |]. rewrite !KO. tauto.
  - intros Ht. destruct (Hc Ht) as (y & Hi & P1). exists y. split; [exact Hi |]. rewrite KO. exact P1.
Qed.

Lemma OBJ : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo).
Proof. exact (ff_Lo _ _ _ _ F). Qed.

Lemma ux_world : wmotr_world bm m -> wmotr_world bm m'.
Proof.
  intros (Hw & Hc & Hfl & Hh & Hr & Hq & Ho).
  split; [exact I |]. split; [exact I |].
  split; [| split; [| split; [| split]]].
  - intros v Hl. change FLOOR_OFF with 104 in Hl. destruct FLn as (f & Lf & Cf).
    rewrite Lf in Hl. injection Hl as <-. destruct Cf as [-> | (b & o & -> & V & _ & _ & P & St)]; [left; reflexivity | right].
    destruct (surf_styp b o V P St) as (t & Lt & Hin). exists b, o, t. exact (conj eq_refl (conj Lt Hin)).
  - rewrite KM by reflexivity. exact Hh.
  - rewrite KM by reflexivity. exact Hr.
  - rewrite KM by reflexivity. exact Hq.
  - destruct Ho as (mb & mo & s & n & Hl & Ls & Hs & Ln & Hn & Hall).
    rewrite OBJ in Hl. injection Hl as <- <-.
    exists bo, oo, s, n. split; [rewrite KM by reflexivity; exact OBJ |].
    split; [rewrite KO; exact Ls |]. split; [exact Hs |]. split; [rewrite KO; exact Ln |]. split; [exact Hn |].
    intros i v Hi Hl2. rewrite KO in Hl2. pose proof (Hall i v Hi Hl2) as Hok.
    pose proof Hok as (cb & co & t & -> & _).
    assert (Hi4 : 0 <= i < 4) by lia.
    pose proof (ff_Co _ _ _ _ F i cb co Hi4 Hl2) as ->. exact (ux_coll_obj co Hok).
Qed.

Lemma new_floor : forall sb so, Mem.load Mint32 m' bm 104 = Some (Vptr sb so) -> ~ wreg rl sb.
Proof.
  intros sb so Hl. destruct FLn as (f & Lf & Cf). rewrite Lf in Hl. injection Hl as ->.
  destruct Cf as [E | (b & o & E & _ & _ & N & _)]; [discriminate E |]. injection E as <- _. exact (wreg_off _ _ _ _ N).
Qed.

Lemma ux_mobj : mobj_apart bm m -> mobj_apart bm m'.
Proof.
  intros Hmo mb mo Hl. rewrite KM in Hl by reflexivity.
  assert (Hl0 := Hl). rewrite OBJ in Hl0. injection Hl0 as <- <-.
  destruct (Hmo bo oo Hl) as (P1 & P2 & P3).
  split; [exact P1 |]. split.
  - intros off sb so Hoff Hl'. destruct Hoff as [-> | [-> | ->]].
    + rewrite KM in Hl' by reflexivity. exact (P2 WALL_OFF sb so (or_introl eq_refl) Hl').
    + intros ->. exact (CLn _ _ Hl' (ffw_wreg_bo bm d)).
    + intros ->. exact (new_floor _ _ Hl' (ffw_wreg_bo bm d)).
  - intros i cb co Hi Hl'. rewrite KO in Hl'. exact (P3 i cb co Hi Hl').
Qed.

Lemma ux_adown : a_down_real bm m' = a_down_real bm m.
Proof.
  unfold a_down_real. rewrite KM by reflexivity.
  destruct (Mem.load Mptr m bm 156) as [[] |] eqn:E; try reflexivity.
  pose proof (ff_Lc _ _ _ _ F) as Lc. change (Mem.load Mint32 m bm 156 = Some (fw_ctl d)) in Lc.
  change Mptr with Mint32 in E. rewrite E in Lc. injection Lc as Ec.
  pose proof (ff_Sctl _ _ _ _ F _ _ (eq_sym Ec)) as Sc.
  rewrite (KS _ _ _ _ Sc) by (vm_compute; reflexivity). reflexivity.
Qed.

Lemma ux_used : used_ok bm m -> used_ok bm m'.
Proof.
  intros U a La. rewrite KM in La by reflexivity. destruct (U a La) as (U1 & U2).
  assert (K136 : Mem.load Mint32 m' bm MARIOOBJ_OFF = Mem.load Mint32 m bm MARIOOBJ_OFF)
    by (rewrite KM by reflexivity; reflexivity).
  assert (Ap : forall ub uo, used_apart bm m ub uo -> used_apart bm m' ub uo).
  { intros ub uo A. split; [exact (proj1 A) |]. intros mb mo Hl. rewrite K136 in Hl. exact (proj2 A mb mo Hl). }
  split.
  - intros Hp. destruct (U1 Hp) as (ub & uo & Lu & (base & top & Hin & Ht & P1 & P2 & P3) & A & (S & PP) & V).
    destruct (PP bo oo OBJ) as (Eu & p & Lp & Fp & Rp). subst ub.
    exists bo, uo. split; [rewrite KM by reflexivity; exact Lu |].
    split; [| split; [exact (Ap _ _ A) | split]].
    + exists base, top. split; [exact Hin |]. split; [exact Ht |]. rewrite !KO. auto.
    + split; [exact S |]. intros mb mo Hl. rewrite K136, OBJ in Hl. injection Hl as <- <-.
      split; [reflexivity |]. exists p. rewrite KO. auto.
    + intros w Lv. rewrite KM in Lv by reflexivity. exact (V w Lv).
  - intros Hcn. destruct (U2 Hcn) as (ub & uo & Lu & (y & Hin & P1) & A & (S & CP)).
    destruct (CP bo oo OBJ) as (Eu & CC). subst ub.
    exists bo, uo. split; [rewrite KM by reflexivity; exact Lu |]. split; [| split; [exact (Ap _ _ A) |]].
    + exists y. split; [exact Hin |]. rewrite KO. exact P1.
    + split; [exact S |]. intros mb mo Hl. rewrite K136, OBJ in Hl. injection Hl as <- <-.
      split; [reflexivity |]. intros i cb co Hi Hl2. rewrite KO in Hl2. exact (CC i cb co Hi Hl2).
Qed.

Lemma ux_anim_w : AnimWorld.anim_w ge bm m -> AnimWorld.anim_w ge bm m'.
Proof.
  intros (ab & bga & bauc & btab & otab & bt & ot & mb & mo & B & ST).
  pose proof B as (Sab & Sga & Sau & L0 & L8 & Lm & Sy & Q1 & Q2 & Q3 & Q4 & _).
  assert (Eab : ab = fw_ab d) by (pose proof (ff_S5 _ _ _ _ F); congruence). subst ab.
  pose proof (ff_Lb _ _ _ _ F) as Lb. rewrite L8 in Lb. injection Lb as -> ->.
  pose proof OBJ as Lo. change MARIOOBJ_OFF with 136 in Lo. rewrite Lm in Lo. injection Lo as -> ->.
  assert (NT : forall id b, Genv.find_symbol ge id = Some b -> b <> btab)
    by (intros id b H; exact (proj1 (Sy id b H))).
  pose proof (AnimKeep.tab_roff ge bm m _ _ _ _ _ F B) as Ntab0. 
  assert (Ntab : roff (rl ++ xgl) btab (Ptrofs.unsigned otab) AnimData.TABSZ).
  { apply (proj2 (roff_app _ _ _ _ _ (HoleX.xgl_hd lp UG))). split; [exact Ntab0 |].
    apply roff_nblk. intros Hr1. destruct (HoleX.rblk_xgl lp UG _ Hr1) as (id & _ & Hs). exact (NT id btab Hs eq_refl). }
  assert (Nga : ~ rblk (rl ++ xgl) bga).
  { pose proof (proj2 (Sy _ _ Sga)) as Gbt.
    intros Hr. destruct (HoleX.hx_app_or _ _ _ Hr) as [Hr1 | Hr1].
    - revert Hr1.
      refine (ffw_rl_not_sym ge bm m _ _ bga F Sga ltac:(vm_compute; reflexivity) _ _ _);
        first [ congruence | exact (AnimKeep.symne_ids ge _ _ _ _ Sga Hbm eq_refl) ].
    - refine (NCs _ _ Sga _ _ _ (or_intror (HoleX.rblk_xgl lp UG _ Hr1))); vm_compute; reflexivity. }
  pose proof (AnimWorld.anim_base_keep ge bm m m' _ (rl ++ xgl) _ bga bauc btab otab _ _ _ _ B W1 Ntab Nga
                NB Hperm Hld (KM Mint32 136 eq_refl) (Kab Mint32 0) (Kab Mint32 8)
                (KM Mint32 144 eq_refl) (KM Mint32 156 eq_refl)) as B'.
  exists (fw_ab d), bga, bauc, btab, otab, (fw_bt d), (fw_ot d), bo, oo. split; [exact B' |].
  intros a La0 Ia. rewrite KM in La0 by reflexivity. pose proof (ST a La0 Ia) as Sa.
  assert (Vbt : Plt (fw_bt d) (Mem.nextblock m)).
  { pose proof B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P & _).
    apply (Mem.perm_valid_block m _ (Ptrofs.unsigned (fw_ot d)) Cur Readable). apply P.
    unfold AnimWorld.BUFSZ. lia. }
  apply (AnimWorld.anim_st_keep m m' _ bga _ _ _ _ Sa (Kab Mint32 4)).
  - intros o ch _. apply KO.
  - intros k rel ch v0 _ _. apply (LD ch _ _ Vbt (dynN _ (ff_Dbt _ _ _ _ F))).
    intros E. exfalso. exact (ff_D2 _ _ _ _ F E).
Qed.

Lemma ux_lvl : AnimWorld.anim_w ge bm m -> lvl_w ge m -> lvl_w ge m'.
Proof.
  intros AW Hl.
  assert (V : forall b, lw_blk ge m b \/ Genv.find_symbol ge mario._gMarioAnimsBuf = Some b -> Plt b (Mem.nextblock m)).
  { intros b [Hb | Hs]; [| exact (symv _ _ Hs)].
    destruct (lw_blk_cases ge m b Hl Hb) as [H | [(id & _ & Hs) | [(id & _ & Hs) | (_ & H)]]];
      [destruct (lvl_sym_ids ge b H) as (id & _ & Hs); exact (symv _ _ Hs) | exact (symv _ _ Hs) | exact (symv _ _ Hs) | exact H]. }
  assert (K : forall b ch z, lw_blk ge m b \/ Genv.find_symbol ge mario._gMarioAnimsBuf = Some b ->
            ~ ablk ge aud_ls_ids b -> ~ ablk ge HoleX.warp_ids b -> Mem.load ch m' b z = Mem.load ch m b z).
  { intros b ch z Hb Na Nw.
    apply (LD ch b z (V b Hb) (HoleX.nchg_rd lp UG UGok m b Hl Hb Na Nw)).
    intros E. exfalso. exact (AnimKeep.lvl_rd_ne_bm ge bm m b AW Hl Hb E). }
  apply (HoleX.lvl_w_unch_ww ge m m');
    [ intros b ch z Hb Na Nw; exact (K b ch z (or_introl Hb) Na Nw) | | exact HAU | exact HWW | exact HCT | exact Hl ].
  intros ab9 Sa z9 _. apply (K ab9 Mint32 z9 (or_intror Sa)).
  - exact (not_aud_sym ge _ ab9 Sa ltac:(vm_compute; reflexivity)).
  - exact (HoleX.not_warp_sym ge _ ab9 Sa ltac:(vm_compute; reflexivity)).
Qed.

Theorem ux_fworld : fworld lp bm m -> fworld lp bm m'.
Proof.
  intros (Ha & Hw & Hmo & Hd & Hf & Hu & Haw & Hl).
  split; [intros v Hl'; apply Ha; rewrite KM in Hl' by reflexivity; exact Hl' |].
  split; [exact (ux_world Hw) |]. split; [exact (ux_mobj Hmo) |].
  split; [rewrite ux_adown; exact Hd |]. split; [exact ux_ffw |]. split; [exact (ux_used Hu) |].
  split; [exact (ux_anim_w Haw) |]. exact (ux_lvl Haw Hl).
Qed.

Lemma ux_slots : coll_slots bm m -> coll_slots bm m'.
Proof.
  apply coll_slots_ext.
  - intros o [-> | [-> | ->]]; apply KM; reflexivity.
  - intros mb mo i L _. rewrite OBJ in L. injection L as <- <-. apply KO.
Qed.
End REB.

(* ---------------------------------------------------------------------- *)
(* 3. The floor height, as numbers.                                        *)
(* ---------------------------------------------------------------------- *)
Section NUM.
Import Reals Lra. Local Open Scope R_scope.
(* the height budget's range *)
Definition yrng (y : float32) : Prop := F32 y = true /\ -11000 <= R2 y <= 2796.
Lemma refresh_num : forall ge m1 y hf, AirMatch.floor_data ge m1 -> yrng y -> HPi (Hit_at ge m1) (ycast (Vsingle y)) hf ->
  (F32 hf = true /\ FLB (R2 hf)) /\ FloorRefreshOK wmotr_floor (R2 y) (R2 hf)
  /\ (R2 hf = -11000 \/ R2 hf <= R2 y + FRESH_SLACK).
Proof.
  intros ge m1 y hf FD (Fy & Ry) HP.
  assert (HB : FloorBound.HitB (Hit_at ge m1)) by (intros x Hx; destruct (FD x Hx) as (A & B & _); auto).
  destruct (FloorBound.ff_height_bound _ y hf HB Fy ltac:(lra) HP) as [-> | (Ht & B)].
  - rewrite FloorBound.B2R_c11000.
    split; [split; [exact FloorBound.F32_c11000 | left; reflexivity] |]. split; left; reflexivity.
  - rewrite Rmax_left in B by lra. destruct (FD hf Ht) as (Fh & _ & Wf).
    split; [split; [exact Fh | right; exact (FloorLow.wmotr_floor_dp _ Wf)] |].
    split; right; [split; [exact Wf | unfold HeightBudgetArith.STEP_UP; lra] | unfold FRESH_SLACK; lra].
Qed.
Lemma budget_rng : forall c, budget_ok c ->
  yrng (c_posy c) /\ yrng (c_gfxy c).
Proof.
  intros c ((Fy & _ & Fg & Hy & Hg & _) & B1 & B2 & _).
  pose proof (credit_nonneg (c_action c) (state_of c) (timer_of c) (R2 (c_vely c))) as N.
  unfold credit_of, PHI_K, PHI_A in *. unfold yrng. repeat split; first [assumption | lra].
Qed.
End NUM.

(* ---------------------------------------------------------------------- *)
(* 4. The row.                                                             *)
(* ---------------------------------------------------------------------- *)
Section ROW.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Variable MWF : mem -> Prop.
Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.
Notation ge := (lp_ge lp).
Notation chg := (HoleX.chg lp UG).
Notation CMF := [mario._gCameraMovementFlags].
Notation V0 := (Vptr bm Ptrofs.zero).

Lemma off_app : forall c1 c2 z s, GeoCalls.off (c1 ++ c2) z s = GeoCalls.off c1 z s && GeoCalls.off c2 z s.
Proof. intros. unfold GeoCalls.off. apply forallb_app. Qed.

Lemma fpx_ld : forall cells gl m m' ch b z,
  forallb (fun c => (0 <=? fst c) && (fst c <=? 4096)) cells = true ->
  UmiFoot.fpx ge bm cells gl m m' -> (b = bm -> GeoCalls.off cells z (size_chunk ch) = true) ->
  ~ UmiFoot.gblk ge gl b -> Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros cells gl m m' ch b z R Fp O Ng. apply (UmiSplit.fpx_load lp bm cells gl m m' ch b z Fp); [| exact Ng].
  intros i Hi (-> & x & s & Hin & Hr). specialize (O eq_refl).
  rewrite forallb_forall in R. pose proof (R _ Hin) as Rd. cbn [fst] in Rd.
  apply andb_true_iff in Rd as (R0 & R1). apply Z.leb_le in R0, R1.
  rewrite UmiFoot.cbase0 in Hr by lia.
  unfold GeoCalls.off in O. rewrite forallb_forall in O. specialize (O _ Hin). cbn [fst snd] in O.
  apply orb_true_iff in O as [O | O]; apply Z.leb_le in O; lia.
Qed.

(* the argument is a pointer: the body's first statement stores through it *)
Lemma umi_ptr : forall m v t m' vr,
  eval_funcall function_entry2 ge m (Internal mario.f_update_mario_inputs) [v] t m' vr ->
  exists b o, v = Vptr b o.
Proof.
  intros m v t m' vr H.
  destruct (UmiSplit.fc1 lp _ _ _ _ _ _ _ _ H eq_refl eq_refl) as (le & le' & t' & out & Hg & X).
  rewrite UmiFoot.umi_body_eq in X.
  assert (X0 : exists t0 le0 m0 o0, exec_stmt function_entry2 ge empty_env le m (UmiFoot.upc 0) t0 le0 m0 o0)
    by (apply RenderAnim.seq_inv in X as [(? & ? & ? & ? & X & _) | (X & _)]; eauto 6).
  destruct X0 as (t0 & le0 & m0 & o0 & X0).
  assert (E0 : exists a s f ty rhs, UmiFoot.upc 0 = Sassign (Efield (Ederef (Etempvar mario._m a) s) f ty) rhs)
    by (do 5 eexists; reflexivity).
  destruct E0 as (a & s & f & ty & rhs & E0). rewrite E0 in X0.
  apply RenderAnim.assign_inv in X0 as (bl & ol & bf & v2 & vs & HL & _).
  assert (E1 : exists b o, eval_expr ge empty_env le m (Etempvar mario._m a) (Vptr b o)).
  { inv HL;
      match goal with HE : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv HE end;
      match goal with HL : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv HL end; eauto. }
  destruct E1 as (b & o & E1). apply eval_expr_Etempvar_val in E1.
  exists b, o. unfold UmiFoot.M._m in *. congruence.
Qed.

(* a global off the statics, gCameraMovementFlags and Mario's state *)
Definition quiet (id : ident) : bool :=
  negb (existsb (Pos.eqb id) (mario._gCameraMovementFlags :: level_update._gMarioStates :: ff_statics)).
Lemma quiet_nb : forall id b, quiet id = true -> Genv.find_symbol ge id = Some b ->
  ~ is_static ge b /\ ~ UmiFoot.gblk ge CMF b
  /\ (Genv.find_symbol ge level_update._gMarioStates = Some bm -> b <> bm).
Proof.
  intros id b Q Hs. unfold quiet in Q. apply negb_true_iff in Q.
  assert (N : forall x, In x (mario._gCameraMovementFlags :: level_update._gMarioStates :: ff_statics) ->
                Genv.find_symbol ge x <> Some b).
  { intros x Hin Hx. pose proof (Genv.genv_vars_inj _ _ _ Hs Hx) as E. subst x.
    assert (T : existsb (Pos.eqb id) (mario._gCameraMovementFlags :: level_update._gMarioStates :: ff_statics) = true)
      by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]). congruence. }
  split; [| split].
  - intros (x & Hin & Hx). exact (N x (or_intror (or_intror Hin)) Hx).
  - intros (x & [<- | []] & Hx). exact (N _ (or_introl eq_refl) Hx).
  - intros Hbm ->. exact (N _ (or_intror (or_introl eq_refl)) Hbm).
Qed.
Lemma quiet_aud : forall id, In id aud_ls_ids -> quiet id = true.
Proof. apply forallb_forall. vm_compute. reflexivity. Qed.
Lemma quiet_wr : forall id, In id SfRow.wr_ids -> quiet id = true.
Proof. apply forallb_forall. vm_compute. reflexivity. Qed.

Lemma ib_and : forall K k m i, UmiFoot.ib bm K m -> Int.not K = k ->
  Mem.load Mint16unsigned m bm 2 = Some (Vint i) -> Int.and i k = Int.zero.
Proof. intros K k m i H <- L. exact (H i L). Qed.

Theorem umi_row : forall fd v, resolves lp mario._update_mario_inputs fd ->
  forall m t m' vr c, mem_ok_lp bm MWF m -> fworld lp bm m ->
    pre_of lp bm mario._update_mario_inputs v m -> mem_ok_lp bm MWF m' ->
    read_cells bm m c -> budget_ok c -> eval_funcall function_entry2 ge m fd [v] t m' vr ->
    (MarioFoot.MF ge bm m m' /\ fworld lp bm m' /\ (exists c', read_cells bm m' c' /\ MoveChain wmotr_floor wmotr_pole wmotr_cannon c c')
     /\ post_of bm mario._update_mario_inputs m' vr)
    /\ (coll_slots bm m -> mpi_in bm m').
Proof.
  intros fd v Hr m t m' vr c Hok Hw (Hgv & _) Hok' Hc Hb Hev.
  pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_mario lp H12) UmiFoot.dm_umi Hr) as ->.
  pose proof Hw as (_ & HWd & _ & Had & Hf & _ & HAW & HL).
  pose proof Hf as (Hgn & (d & F) & FD). pose proof (proj1 (proj2 FD)) as SQ.
  assert (Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm).
  { destruct HAW as (? & ? & ? & ? & ? & ? & ? & ? & ? & B & _). do 20 (destruct B as (_ & B)). exact B. }
  destruct (umi_ptr _ _ _ _ _ Hev) as (b0 & o0 & ->).
  assert (Ev : b0 = bm /\ o0 = Ptrofs.zero)
    by (destruct Hgv as (gb & Hg & Hl); exact (Hgms m (proj2 (proj2 Hok)) gb b0 o0 Hg Hl)).
  destruct Ev as (-> & ->).
  (* the controller's A bits are clear *)
  assert (Cok : UmiSplit.ctl_ok bm m).
  { intros bc oc L. split.
    - intros ->. pose proof (ff_Lc _ _ _ _ F) as Lc. change FFW_CTL with 156 in Lc. rewrite L in Lc.
      injection Lc as Ec. destruct (ff_Wc _ _ _ _ F) as (b & o & E & _ & _ & _ & N). rewrite <- Ec in E.
      injection E as <- _. exact (ffw_roff_bm bm d _ _ _ N eq_refl).
    - intros k w [-> | ->] L2.
      + unfold a_down_real in Had. change Mptr with Mint32 in Had. rewrite L, L2 in Had.
        apply negb_false_iff in Had. exact (Int.same_if_eq _ _ Had).
      + exact (Hnoa m (proj2 (proj2 Hok)) bc oc w L L2). }
  destruct (GeoSquish.geo_in_fw lp bm m d c F HL ltac:(exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HWd))))))) Hc Hb)
    as (Gi & Dg).
  destruct (GeoSquish.umi_squish lp H12 bm Hbm m d _ _ _ _ t m' vr F SQ Cok Dg Gi Hev)
    as ((IS & IA & IT & IG) & _ & _ & (inp & Li) & m1 & m2 & Fp & _ & Wf1 & _ & HE & Fs & Ffl).
  destruct HE as (ma & xv & zv & hf & hc & (Sj & _) & P & Q & WLa & C).
  assert (Vbm : Plt bm (Mem.nextblock m)) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) Hgn).
  pose proof Fp as (_ & N1 & P1). pose proof Sj as (_ & Pj). pose proof Fs as (_ & N2 & P2).
  assert (NBj : Ple (Mem.nextblock m1) (Mem.nextblock ma)) by exact (GeoCalls.stp_nb ge bm _ _ _ Sj).
  (* m -> ma: the prefix and the walk *)
  assert (H1 : forall ch b z, (b = bm -> GeoCalls.off UmiFoot.pre_cells z (size_chunk ch) = true) ->
             Mem.load ch m1 b z = Mem.load ch m b z)
    by (intros ch b z O; exact (fpx_ld UmiFoot.pre_cells [] _ _ ch b z eq_refl Fp O ltac:(intros (x & [] & _)))).
  assert (H2 : forall ch b z, Plt b (Mem.nextblock m) -> ~ is_static ge b ->
             (b = bm -> GeoCalls.off UmiFoot.pre_cells z (size_chunk ch) = true
                        /\ GeoCalls.off GeoSquish.WA z (size_chunk ch) = true) ->
             Mem.load ch ma b z = Mem.load ch m b z).
  { intros ch b z V Ns O.
    rewrite <- (H1 ch b z (fun E => proj1 (O E))).
    apply (GeoCalls.stp_ld ge bm _ _ _ ch b z Sj); [unfold Mem.valid_block; rewrite N1; exact V |].
    intros i Hi. split; [exact Ns |]. intros E x s Hin Hrg. destruct (O E) as (_ & O2).
    unfold GeoCalls.off in O2. rewrite forallb_forall in O2. specialize (O2 _ Hin). cbn [fst snd] in O2.
    apply orb_true_iff in O2 as [O2 | O2]; apply Z.leb_le in O2; lia. }
  (* ma -> m2: nothing, or the real level_trigger_warp *)
  destruct (SfRow.lu_sym lp H12 level_update._sDelayedWarpOp ltac:(intros E; vm_compute in E; discriminate E)) as (wo & Hwo).
  destruct (SfRow.lu_sym lp H12 level_update._sSourceWarpNodeId ltac:(intros E; vm_compute in E; discriminate E)) as (ws & Hws).
  assert (C2 : Q2 (LtwFrame.aki lp LtwFrame.ltw_ws bm) ma m2
             /\ (AudioInv.AudioInv ge ma -> AudioInv.AudioInv ge m2) /\ (warp_w ge ma -> warp_w ge m2)).
  { destruct C as [(-> & _) | (_ & tw & vw & Hcall)]; [split; [apply Q2_refl | tauto] |].
    split; [exact (LtwFrame.ltw_frame lp H12 bm _ _ _ _ _ Hcall) |].
    split; [exact (LtwAudio.ltw_ai lp H12 bm (SfRow.NLm lp bm Hbm) _ _ _ _ _ Hcall) |].
    exact (LtwFrame.ltw_warp_w lp H12 bm wo ws Hbm Hwo Hws _ (Int.repr 18) _ _ _ (or_introl eq_refl) Hcall). }
  destruct C2 as (Q2w & AIw & WWw). clear C.
  assert (H3 : forall ch b z, ~ LsContract.gblk ge LtwFrame.ltw_ws b -> ~ UmiFoot.gblk ge CMF b ->
             (b = bm -> GeoCalls.off [(38, 2)] z (size_chunk ch) = true
                        /\ GeoCalls.off UmiFoot.suf_cells z (size_chunk ch) = true) ->
             Mem.load ch m' b z = Mem.load ch ma b z).
  { intros ch b z Nw Nc O. rewrite (fpx_ld UmiFoot.suf_cells CMF _ _ ch b z eq_refl Fs (fun E => proj2 (O E)) Nc).
    apply (Q2_load _ _ _ Q2w). intros i Hi. split; [exact Nw |]. intros (E & Hrg).
    destruct (O E) as (O1 & _). unfold GeoCalls.off in O1. cbn [forallb fst snd] in O1.
    unfold LtwFrame.OFS_INV in Hrg. rewrite andb_true_r in O1.
    apply orb_true_iff in O1 as [O1 | O1]; apply Z.leb_le in O1; lia. }
  assert (Cg : forall b, ~ chg b -> ~ is_static ge b /\ ~ LsContract.gblk ge LtwFrame.ltw_ws b /\ ~ UmiFoot.gblk ge CMF b).
  { intros b N. split; [| split]; intros (x & Hin & Hx); apply N; right; exists x; (split; [| exact Hx]);
      unfold UG; cbn [In].
    - right. apply in_or_app. left. exact Hin.
    - right. apply in_or_app. right. exact Hin.
    - destruct Hin as [<- | []]. left. reflexivity. }
  (* the whole call's footprint *)
  assert (LD : forall ch b z, Plt b (Mem.nextblock m) -> ~ chg b ->
             (b = bm -> GeoCalls.off UW z (size_chunk ch) = true) -> Mem.load ch m' b z = Mem.load ch m b z).
  { intros ch b z V N O. destruct (Cg b N) as (A1 & A2 & A3).
    rewrite (H3 ch b z A2 A3).
    - apply (H2 ch b z V A1). intros E. specialize (O E). unfold UW in O. rewrite !off_app in O.
      apply andb_true_iff in O as (O1 & O). apply andb_true_iff in O as (O2 & _). auto.
    - intros E. specialize (O E). unfold UW in O. rewrite !off_app in O.
      apply andb_true_iff in O as (_ & O). apply andb_true_iff in O as (_ & O). apply andb_true_iff in O as (O3 & O4). auto. }
  assert (NCm : ~ chg bm) by exact (NCbm lp bm Hbm).
  destruct (Cg bm NCm) as (Sm & Wm & Cm).
  assert (H3m : forall ch z, GeoCalls.off [(38, 2)] z (size_chunk ch) = true
                /\ GeoCalls.off UmiFoot.suf_cells z (size_chunk ch) = true -> Mem.load ch m' bm z = Mem.load ch ma bm z)
    by (intros ch z O; exact (H3 ch bm z Wm Cm (fun _ => O))).
  assert (NB : Ple (Mem.nextblock m) (Mem.nextblock m')).
  { rewrite N2. rewrite <- N1. exact (Ple_trans _ _ _ NBj (proj1 (proj2 Q2w))). }
  assert (PM : forall b o k p, Mem.perm m b o k p -> Mem.perm m' b o k p).
  { intros b o k p H. apply P2. apply (Q2_perm _ _ _ Q2w).
    assert (H' : Mem.perm m1 b o k p) by (apply P1; exact H).
    exact (proj1 (Pj b o k p (Mem.perm_valid_block _ _ _ _ _ H')) H'). }
  assert (CLK : forall gp, closed_by gp m -> syms_mapped ge gp -> gp bm <> None ->
      exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m' /\ syms_mapped ge gp').
  { intros gp0 HC0 HS0 HM0.
    assert (Hvok : Forall (vok gp0) [V0]).
    { constructor; [| constructor]. apply vok_mk_ptr. exact (closed_mapped_flat _ _ _ HC0 HM0). }
    destruct (funcall_closed ge m _ _ t m' vr gp0 Hev HC0 HS0 Hvok) as (gp' & I & HC' & HS' & _).
    exists gp'. split; [| exact (conj HC' HS')].
    intros b Hb'. destruct (gp0 b) as [[b1 dd]|] eqn:E0; [| congruence]. rewrite (I _ _ _ E0). discriminate. }
  (* the audio state and the warp cells *)
  assert (HAU : aud_w ge m').
  { apply (aud_w_unch ge m2 m').
    { intros b ch z (g & Hin & Hg). destruct (quiet_nb g b (quiet_aud g Hin) Hg) as (_ & Nc & Nb).
      exact (fpx_ld UmiFoot.suf_cells CMF _ _ ch b z eq_refl Fs (fun E => False_ind _ (Nb Hbm E)) Nc). }
    apply AudioInv.aud_w_eq, AIw, AudioInv.aud_w_eq.
    apply (aud_w_unch ge m ma); [| exact (lvl_w_aud ge m HL)].
    intros b ch z (g & Hin & Hg). destruct (quiet_nb g b (quiet_aud g Hin) Hg) as (Ns & _ & Nb).
    exact (H2 ch b z (symv lp m Hgn g b Hg) Ns (fun E => False_ind _ (Nb Hbm E))). }
  assert (HWW : warp_w ge m').
  { apply (SfRow.warp_w_keep ge m2 m').
    { intros g b ch Hin Hg. destruct (quiet_nb g b (quiet_wr g Hin) Hg) as (_ & Nc & Nb).
      exact (fpx_ld UmiFoot.suf_cells CMF _ _ ch b 0 eq_refl Fs (fun E => False_ind _ (Nb Hbm E)) Nc). }
    apply WWw. apply (SfRow.warp_w_keep ge m ma); [| exact (proj1 (proj2 (proj2 HL)))].
    intros g b ch Hin Hg. destruct (quiet_nb g b (quiet_wr g Hin) Hg) as (Ns & _ & Nb).
    exact (H2 ch b 0 (symv lp m Hgn g b Hg) Ns (fun E => False_ind _ (Nb Hbm E))). }
  assert (HCT : cut_w ge m').
  { apply (HoleX.cut_w_keep ge m m'); [| exact HL]. intros b Hs.
    apply (LD Mint8unsigned b 0 (symv lp m Hgn _ b Hs)).
    - exact (HoleX.nchg_id lp UG camera._sObjectCutscene b Hs ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    - intros E. exfalso. exact (AnimKeep.symne_ids ge _ _ _ _ Hs Hbm ltac:(vm_compute; reflexivity) E). }
  (* the new floor, floor height, height and ceiling *)
  destruct P as ((y & f & Ly & Yk & Lf & Hfl & HP) & _ & _ & Lfh & _).
  destruct Q as (_ & cl & Lcl & Hcl).
  pose proof Wf1 as (_ & _ & _ & W4 & W5 & W6 & _).
  assert (NRm : forall b z n, roff (ff_rl_of bm d) b z n -> b <> bm) by exact (ffw_roff_bm bm d).
  assert (FLn : exists f, Mem.load Mint32 m' bm 104 = Some f /\ (f = Vint Int.zero \/ surf lp bm m d f)).
  { exists f. split; [rewrite H3m by (split; reflexivity); exact Lf |].
    destruct Hfl as [-> | (hd & Hp & Ho)]; [left; reflexivity | right].
    destruct (W4 hd f Hp Ho) as (b & o & -> & Vb & Rb & Nb & _).
    exists b, o. split; [reflexivity |]. rewrite N1 in Vb. split; [exact Vb |]. split; [exact Rb |].
    split; [exact Nb |]. split; [exact (proj2 (W6 hd Hp) b o Ho) |].
    destruct (W5 hd b o Hp Ho) as (ty & Lt & Hty). exists ty. split; [| exact Hty].
    rewrite <- Lt. symmetry. apply H1. intros E. exfalso. exact (NRm b _ _ Nb E). }
  assert (CLn : forall sb so, Mem.load Mint32 m' bm 100 = Some (Vptr sb so) -> ~ wreg (ff_rl_of bm d) sb).
  { intros sb so L. rewrite H3m in L by (split; reflexivity). rewrite Lcl in L. injection L as ->.
    destruct Hcl as [(E & _) | (hd & Hch & Ho & _)]; [discriminate E |].
    destruct (W4 hd _ (CeilPair.ceil_head_part _ _ _ Hch) Ho) as (b & o & E & _ & _ & Nb & _).
    injection E as <- _. exact (wreg_off _ _ _ _ Nb). }
  assert (INn : exists i, Mem.load Mint16unsigned m' bm 2 = Some (Vint i) /\ Int.and i (Int.repr 2178) = Int.zero)
    by (exists inp; split; [exact Li | exact (ib_and _ _ _ _ IA eq_refl Li)]).
  assert (KR1 : keepR (ff_rl_of bm d) m m1)
    by (intros ch b z _ N; apply H1; intros E; exfalso; exact (NRm b _ _ N E)).
  pose proof (wptr_keep_rl ge bm m m1 d F Hgn KR1) as WK1.
  assert (WD1 : world_data ge m1).
  { apply (floor_data_keep2 ge m m1 (ff_rl_of bm d)) with (gp := fw_gp d);
      [rewrite N1; apply Ple_refl | intros b o k p _ H; apply P1; exact H | exact KR1 | exact (ff_W _ _ _ _ F)
      | exact WK1 | exact FD]. }
  pose proof (proj1 WD1) as FD1.
  (* the new floor, a listed surface of m1, is a pool slot *)
  assert (SLn : slot_next ge bm m m').
  { intros bs P0 so sb s Hs Lp Lf9. change FFW_FLOOR with 104 in Lf9.
    rewrite <- (WK1 _ bs (or_introl eq_refl) Hs) in Lp.
    refine (slot_next_listed ge bm m1 m' (proj2 (proj2 WD1)) _ bs P0 so sb s Hs Lp Lf9).
    intros sb9 s9 L9. change FFW_FLOOR with 104 in L9. rewrite H3m in L9 by (split; reflexivity).
    rewrite Lf in L9. injection L9 as ->. destruct Hfl as [E | HL9]; [discriminate E | exact HL9]. }
  destruct (budget_rng c Hb) as (Ry & Rg).
  assert (Y : yrng y) by (destruct Yk as [-> | ->]; auto).
  destruct (refresh_num ge m1 y hf FD1 Y HP) as (Rh & FRO & SLK).
  assert (Ly' : Mem.load Mfloat32 m' bm 64 = Some (Vsingle y)) by (rewrite H3m by (split; reflexivity); exact Ly).
  assert (Lh' : Mem.load Mfloat32 m' bm 112 = Some (Vsingle hf)) by (rewrite H3m by (split; reflexivity); exact Lfh).
  pose proof (KM lp bm Hbm m m' Hgn LD) as KMm.
  pose proof (KO lp bm m m' d Hgn F LD) as KOm.
  split.
  2: { intros HCS. split; [exact (ux_slots lp bm Hbm m m' d Hgn F LD HCS) |].
       intros y9 fh9 L1 L2. change OFS_POSY with 64 in L1. change OFS_FLOORH with 112 in L2.
       rewrite Ly' in L1. rewrite Lh' in L2. injection L1 as <-. injection L2 as <-. exact SLK. }
  split.
  { (* the stores: the statics, level_trigger_warp's globals and Mario's state *)
    apply (MarioFoot.mf_hole_t ge bm Hbm m m' _ _ (XIDS ++ UG) Hf HL NB (ff_Lo _ _ _ _ F)).
    - vm_compute. reflexivity.
    - left. vm_compute. reflexivity.
    - intros ch b z V N Nb _. apply (LD ch b z V); [| intros E; exfalso; exact (Nb E)].
      intros [(id & I & S) | (id & I & S)]; [exact (N id (in_or_app _ _ _ (or_introl I)) S) | exact (N id (in_or_app _ _ _ (or_intror I)) S)].
    - (* the flags: kept up to m2, and their bit 11 is not turned on after it *)
      right. apply (MarioFoot.flg_trans ge _ m2 _).
      + apply MarioFoot.flg_same. intros b S. unfold MarioFoot.same.
        assert (Nst : ~ is_static ge b) by (intros (x & Ix & Sx); pose proof (Genv.genv_vars_inj _ _ _ Sx S) as Ex; subst x; revert Ix; vm_compute; intuition discriminate).
        assert (Nlt : ~ LsContract.gblk ge LtwFrame.ltw_ws b) by (intros (x & Ix & Sx); pose proof (Genv.genv_vars_inj _ _ _ Sx S) as Ex; subst x; revert Ix; vm_compute; intuition discriminate).
        assert (Nbm : b <> bm) by (intros ->; pose proof (Genv.genv_vars_inj _ _ _ S Hbm) as Ex; vm_compute in Ex; discriminate Ex).
        transitivity (Mem.load Mint16signed ma b 0).
        * apply (Q2_load _ _ _ Q2w). intros i _. split; [exact Nlt | intros (E & _); exact (Nbm E)].
        * exact (H2 Mint16signed b 0 (symv lp m Hgn _ b S) Nst (fun E => False_ind _ (Nbm E))).
      + apply Ffl. rewrite <- N2. exact (Ple_trans _ _ _ Hgn NB).
    - intros o [-> | [-> | ->]]; apply KMm; vm_compute; reflexivity.
    - intros o [-> | [-> | [-> | ->]]]; apply KMm; vm_compute; reflexivity. }
  split; [exact (ux_fworld lp bm Hbm m m' d Hgn F FD NB PM LD CLK FLn SLn CLn INn HAU HWW HCT Hw) |].
  split.
  - (* the height cells: S_refresh, or S_oob *)
    destruct Hc as (L1 & L2 & L3 & L4 & L5 & L6 & bo & oo & L7 & L8).
    pose proof (ff_Lo _ _ _ _ F) as Lo. change FFW_OBJ with 136 in Lo.
    assert (L7' : Mem.load Mint32 m bm 136 = Some (Vptr bo oo)) by exact L7.
    rewrite Lo in L7'. injection L7' as <- <-.
    exists (mkCells (c_action c) (c_state c) (c_timer c) y (c_vely c) hf (c_gfxy c)). split.
    + split; [rewrite KMm by reflexivity; exact L1 |]. split; [rewrite KMm by reflexivity; exact L2 |].
      split; [rewrite KMm by reflexivity; exact L3 |]. split; [exact Ly' |].
      split; [rewrite KMm by reflexivity; exact L5 |]. split; [exact Lh' |].
      exists (fw_bo d), (fw_oo d). split; [rewrite KMm by reflexivity; exact L7 | rewrite KOm; exact L8].
    + apply rt_step. destruct Hb as ((_ & Fv & _ & _ & _ & _ & Rv) & _). split.
      * repeat split; cbn [c_posy c_vely c_gfxy c_floorh]; first [assumption | apply Y | apply Rg | apply Rh | apply Rv].
      * destruct Yk as [-> | ->]; [apply S_refresh | apply S_oob]; first [reflexivity | exact FRO].
  - (* the floor is NULL, or the floor refresh is fresh *)
    assert (E : post_of bm mario._update_mario_inputs m' vr = (floor_null bm m' \/ fresh bm m')) by reflexivity.
    rewrite E. clear E.
    destruct FLn as (f' & Lf' & [-> | (b & o & -> & _)]); [left; exact Lf' | right].
    apply fresh_mk.
    + intros y9 fh9 A B. change OFS_POSY with 64 in A. change OFS_FLOORH with 112 in B.
      rewrite Ly' in A. rewrite Lh' in B. injection A as <-. injection B as <-.
      split; [exact FRO | right; exact SLK].
    + split.
      * change WL_OFF with 118. rewrite H3m by (split; reflexivity). exact WLa.
      * intros i L. split; [exact (ib_and _ _ _ _ IS eq_refl L) |].
        change (Int.repr 1280) with (Int.or (Int.repr 1024) (Int.repr 256)).
        rewrite Int.and_or_distrib, (ib_and _ (Int.repr 1024) _ _ IT eq_refl L), (ib_and _ (Int.repr 256) _ _ IG eq_refl L). apply Int.or_idem.
    + exists b, o. exact Lf'.
Qed.

End ROW.
