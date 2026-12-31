(* CamPhi.v: the level's second slice, the camera statement in it, from clause H at stage Se.
     cam_phi    the camera statement keeps phiw, clause by clause across CamKeep.cam_ran
     cam_ow     and the object world
     post_cut   the slice keeps mem_ok, phiw and the object world *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require camera level_update mario object_list_processor save_file.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal AGates NoAImpliesNoFlyLinked OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA Require Import CamFlag CamHoleTab CamHole CamEffTab CamEff CamKnowTab CamKnow CamLeft CamStatTab CamStat CamPlayTab CamPlay CamShot CamCut CamUpdTab CamUpd.
From SM64.Proofs Require FpuFloor MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require FfWorld AudioInv TabDef Tabs CamRows LevelFlank LevelKeep RenderKeep ObjWorld RenderAnim.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame HoldBody HoldSteps CamStep.
From SM64.Proofs.WMotRRequiresA Require SavePin CamEnd LvlSave LevelGvars PollKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import CamKeep.
From SM64.Proofs.WMotRRequiresA Require HeightInvariant NoAActions FrameSplit LoadPhi PoolData AnimKeep AnimWorld FloorExec.
From SM64.Proofs.WMotRRequiresA Require Import FloorList RegRange.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.


From SM64.Proofs Require Import ClosedMem.
From SM64.Proofs Require ClightClosed.
(* the blocks of a list of globals, as whole regions *)
Section BL.
Variable ge : genv.
Definition blk1 (x : ident) : list (option val) := match Genv.find_symbol ge x with Some b => [Some (Vptr b Ptrofs.zero)] | None => [] end.
Definition blks (L : list ident) : list (option val) := flat_map blk1 L.
Lemma blks_in : forall L x b, In x L -> Genv.find_symbol ge x = Some b -> rblk (blks L) b.
Proof. intros L x b I S. exists Ptrofs.zero. apply in_flat_map. exists x. split; [ exact I | ]. unfold blk1. rewrite S. left. reflexivity. Qed.
Lemma blks_inv : forall L b, rblk (blks L) b -> exists x, In x L /\ Genv.find_symbol ge x = Some b.
Proof.
  intros L b (o & I). apply in_flat_map in I as (x & Ix & I). exists x. split; [ exact Ix | ]. unfold blk1 in I. destruct (Genv.find_symbol ge x) as [b1|]; [ | destruct I ].
  destruct I as [I | []]. injection I as -> _. reflexivity.
Qed.
Lemma blks_ptr : forall L, FfWorld.allptr (blks L).
Proof. intros L v I. apply in_flat_map in I as (x & _ & I). unfold blk1 in I. destruct (Genv.find_symbol ge x) as [b1|]; [ | destruct I ]. destruct I as [<- | []]. eauto. Qed.
Lemma blks_hd : forall L vs, hd_ptr vs -> hd_ptr (blks L ++ vs).
Proof. intros L vs H. pose proof (FfWorld.allptr_hd _ (blks_ptr L)) as Q. destruct (blks L) as [|v l]; [ exact H | exact Q ]. Qed.
End BL.
Definition WL : list ident := ch_FP ++ XP2 ++ map fst ch_pins.

Lemma pin_in : forall x c, pin_of x ch_pins = Some c -> In x (map fst ch_pins).
Proof. exact (fun x c => pin_of_in x ch_pins c). Qed.
Lemma idf_in : forall x (L : list ident), mem_idf x L = true -> In x L.
Proof. exact (fun x L => MtxfBody.mem_id_In x L). Qed.
Lemma nin : forall x (L : list ident), In x L -> mem_idf x L = false -> False.
Proof. intros x L I E. rewrite (In_mem_idf _ _ I) in E. discriminate E. Qed.
Lemma app3 : forall (x : ident) A B C, In x (A ++ B ++ C) <-> In x A \/ In x B \/ In x C.
Proof. intros. rewrite !in_app_iff. tauto. Qed.
Definition wl_or : forall x, In x WL <-> In x ch_FP \/ In x XP2 \/ In x (map fst ch_pins) := fun x => app3 x ch_FP XP2 (map fst ch_pins).

(* lvl_w from its own globals kept, and the camera, audio and table clauses after *)
Lemma lvl_next : forall (G : genv) m m', (forall id b, Genv.find_symbol G id = Some b -> In id FfWorld.lvl_ids -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  FfWorld.cam_w G m' -> FfWorld.aud_w G m' -> TabDef.TABS G m' -> FfWorld.lvl_w G m -> FfWorld.lvl_w G m'.
Proof.
  intros G m m' U' CM' AD' TW' ((L1 & LC) & L2 & (W1 & W2 & W3 & W4 & W5) & CW & AW & EW & _).
  split; [| split; [| split; [| split]]].
  - split.
    + intros b Hs. rewrite (U' _ b Hs ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)). exact (L1 b Hs).
    + intros b Hs. rewrite (U' _ b Hs ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)). exact (LC b Hs).
  - intros b Hs. rewrite (U' _ b Hs ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)). exact (L2 b Hs).
  - split; [| split; [| split; [| split]]].
    + intros bp bw Hp Hw. rewrite (U' _ bp Hp ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)), (U' _ bw Hw ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)).
      exact (W1 bp bw Hp Hw).
    + intros b Hs. rewrite (U' _ b Hs ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)). exact (W2 b Hs).
    + intros b Hs. rewrite (U' _ b Hs ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)). exact (W3 b Hs).
    + intros bo bs Ho Hs. rewrite (U' _ bo Ho ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)), (U' _ bs Hs ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)).
      exact (W4 bo bs Ho Hs).
    + intros bo Ho. rewrite (U' _ bo Ho ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)). exact (W5 bo Ho).
  - intros bc bp Sc Sp.
    destruct (CW bc bp Sc Sp) as (L24 & B16 & PA & P1 & P3 & DM & MX).
    pose proof (U' _ bc Sc ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)) as Kc.
    pose proof (U' _ bp Sp ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)) as Kp.
    split; [intros j Hj; rewrite !Kc; exact (L24 j Hj) |].
    split; [intros z Hz; rewrite Kc; exact (B16 z Hz) |].
    split; [intros k' n Hk' Hl; rewrite Kp in Hl; exact (PA k' n Hk' Hl) |].
    split; [intros b1 S1; rewrite (U' _ b1 S1 ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)); exact (P1 b1 S1) |].
    split; [intros b3 S3; rewrite (U' _ b3 S3 ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)); exact (P3 b3 S3) |].
    split; [intros bd Sd; rewrite (U' _ bd Sd ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)); exact (DM bd Sd) |].
    intros bx Sx; rewrite (U' _ bx Sx ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)); exact (MX bx Sx).
  - split; [ | split; [ split | exact (conj CM' (conj AD' TW')) ] ].
    + intros ga Sa. rewrite (U' _ ga Sa ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)). exact (AW ga Sa).
    + intros be Se. rewrite (U' _ be Se ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)). exact (proj1 EW be Se).
    + intros be Se. rewrite (U' _ be Se ltac:(unfold FfWorld.lvl_ids; cbn [In]; auto 20)). exact (proj2 EW be Se).
Qed.
Lemma lvl_off : forallb off_fp FfWorld.lvl_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tab_off : forallb off_fp TabDef.tab_ids = true.
Proof. vm_compute. reflexivity. Qed.

Section CPHI.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hfloor : os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
Notation Fw := (HF.Fw lp bm bc oc0 SafeB).
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).
Notation MWF := (MWF_real lp bm bc oc0 SafeB).



(* ---- phiw across the walk's footprint ---- *)
Section PHI.
Variables (m m' : mem) (cb : block) (co : ptrofs).
Hypothesis Ph : RenderKeep.phiw lp bm m.
Hypothesis Ran : cam_ran lp m m' cb co.
Notation z0 := (Ptrofs.unsigned co).
Notation nl := (Mem.nextblock m).
Let F : FR G ch_FP ch_pins cb z0 cf_SZ nl XP2 m m'.
Proof. exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 Ran)))))). Qed.
Let Hgn : Ple (Genv.genv_next G) nl.
Proof. exact (phiw_next lp bm m Ph). Qed.
Let Hcb : Ple (Genv.genv_next G) cb.
Proof. exact (proj1 (proj2 Ran)). Qed.
Lemma s_cb : forall g b, Genv.find_symbol G g = Some b -> b <> cb.
Proof. intros g b S E. subst b. exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Hcb)). Qed.
Lemma s_nl : forall g b, Genv.find_symbol G g = Some b -> Plt b nl.
Proof. intros g b S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Hgn). Qed.
Lemma k_sym : forall x b, off_fp x = true -> Genv.find_symbol G x = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
Proof. intros x b E S. exact (fr_cell lp cb z0 nl s_cb s_nl x b m m' E S (Ple_refl _) F). Qed.
(* the written regions: the footprint's globals and the Camera's bytes *)
Definition fpl : list (option val) := blks G WL.
Definition RL : list (option val) := fpl ++ [Some (Vptr cb co); Some (Vint (Int.repr cf_SZ))].
Definition fpl_in : forall x b, In x WL -> Genv.find_symbol G x = Some b -> rblk fpl b := blks_in G WL.
Definition fpl_inv : forall b, rblk fpl b -> exists x, In x WL /\ Genv.find_symbol G x = Some b := blks_inv G WL.
Definition fpl_ptr : FfWorld.allptr fpl := blks_ptr G WL.
Lemma RL_hd : hd_ptr RL.
Proof. exact (blks_hd G WL [Some (Vptr cb co); Some (Vint (Int.repr cf_SZ))] I). Qed.
Opaque fpl WL.
Lemma roff_RL : forall b y n, roff RL b y n <-> ~ rblk fpl b /\ (b <> cb \/ z0 + cf_SZ <= y \/ y + n <= z0).
Proof.
  intros b y n. unfold RL. rewrite roff_app by exact I. split.
  - intros (A & B). split; [ intros X; exact (wreg_off _ _ _ _ A (FfWorld.allptr_wreg _ _ fpl_ptr X)) | ].
    destruct (B cb co (Some cf_SZ) (or_introl eq_refl)) as [N | N]; [ left; congruence | right; exact N ].
  - intros (A & B). split; [ exact (roff_nblk _ _ _ _ A) | ]. intros b' o s [E | []]. injection E as <- <- <-.
    destruct B as [B | B]; [ left; congruence | right; exact B ].
Qed.
Lemma WL_or : forall x, In x WL <-> In x ch_FP \/ In x XP2 \/ In x (map fst ch_pins).
Proof. exact (fun x => wl_or x). Qed.
Lemma off_WL : forall x, off_fp x = true -> ~ In x WL.
Proof.
  intros x E I. destruct (off3 x E) as (A & B & C). apply WL_or in I. destruct I as [I | [I | I]]; [ exact (nin _ _ I A) | exact (nin _ _ I B) | exact (nin _ _ I C) ].
Qed.
Lemma sym_fpl : forall x b, off_fp x = true -> Genv.find_symbol G x = Some b -> ~ rblk fpl b.
Proof. intros x b E S X. destruct (fpl_inv b X) as (y & I & S'). rewrite (Genv.genv_vars_inj G _ _ S' S) in I. exact (off_WL x E I). Qed.
Lemma sym_RL : forall x b y n, off_fp x = true -> Genv.find_symbol G x = Some b -> roff RL b y n.
Proof. intros x b y n E S. apply roff_RL. split; [ exact (sym_fpl x b E S) | left; exact (s_cb x b S) ]. Qed.
Lemma dyn_fpl : forall b, Ple (Genv.genv_next G) b -> ~ rblk fpl b.
Proof. intros b N X. destruct (fpl_inv b X) as (y & _ & S). exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N)). Qed.
Lemma WL_app : forall x, In x ch_FP \/ In x XP2 \/ In x (map fst ch_pins) -> In x WL.
Proof. intros x. exact (proj2 (WL_or x)). Qed.
Lemma keep_RL : keepR RL m m'.
Proof.
  intros ch b y V N. apply roff_RL in N as (N & C). destruct F as (_ & U). apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i Hi. split; [ | split ].
  - intros [(g & Hg & S) | [L | (E & L)]]; [ | exact (Plt_strict _ (Plt_Ple_trans _ _ _ V L)) | destruct C as [C | C]; [ exact (C E) | lia ] ].
    apply N, (fpl_in g); [ apply WL_app; left; exact (idf_in _ _ Hg) | exact S ].
  - intros (x & c & Hp1 & S & _). apply N, (fpl_in x); [ apply WL_app; right; right; exact (pin_in x c Hp1) | exact S ].
  - intros (g & Hg & S). apply N, (fpl_in g); [ apply WL_app; right; left; exact (idf_in _ _ Hg) | exact S ].
Qed.
Lemma keep_app : forall rl, keepR (rl ++ RL) m m'.
Proof. intros rl ch b y V N. apply keep_RL; [ exact V | ]. exact (proj2 (proj1 (roff_app _ _ _ _ _ RL_hd) N)). Qed.

(* a pool's bytes are off the Camera *)
Lemma cam_pool : forall id n bs P o, In (id, n) FfWorld.cam_pools -> Genv.find_symbol G id = Some bs -> Mem.load Mint32 m bs 0 = Some (Vptr P o) ->
  Ple (Genv.genv_next G) P -> roff RL P (Ptrofs.unsigned o) n.
Proof.
  intros id n bs P o I S L N. apply roff_RL. split; [ exact (dyn_fpl P N) | ].
  destruct (proj1 Ran) as (ga & a & o1 & Sa & La & Lc). destruct Ph as (_ & _ & _ & _ & _ & _ & Lw).
  destruct (proj1 (proj2 (FfWorld.lvl_w_cam _ _ Lw)) ga a o1 Sa La) as (cb1 & co1 & Lc1 & _ & _ & _ & _ & Ap & _). rewrite Lc in Lc1. injection Lc1 as <- <-.
  destruct (Ap id n bs P o I S L) as [X | X]; [ left; exact X | right ]. unfold cf_SZ. unfold FfWorld.CAM_SZ in X. lia.
Qed.
Lemma wff_RL : forall gp rl, PoolData.pool_data G m -> FloorExec.Wff G m gp FfWorld.SZ_SURFACE rl -> FloorExec.Wff G m gp FfWorld.SZ_SURFACE (rl ++ RL).
Proof.
  intros gp rl (P & no & so & NP & (bs & Ss & Ls) & (bn & Sn & Ln) & Hns & Hso & Hsl) W.
  pose proof (cam_pool _ 110400 bs P so (or_introl eq_refl) Ss Ls NP) as Rs.
  pose proof (cam_pool _ 56000 bn P no (or_intror (or_introl eq_refl)) Sn Ln NP) as Rn.
  apply AnimWorld.Wff_ext; [ exact RL_hd | | | exact W ].
  - intros id bp I S (o & X). unfold RL in X. apply in_app_or in X as [X | X].
    + apply (sym_fpl id bp); [ | exact S | exists o; exact X ]. unfold part_ids in I. destruct I as [<- | [<- | []]]; vm_compute; reflexivity.
    + destruct X as [X | [X | []]]; [ injection X as X _; exact (s_cb id bp S (eq_sym X)) | discriminate X ].
  - intros hd Hh. pose proof (Hsl hd Hh) as SL. split.
    + destruct W as (_ & _ & W3 & _). pose proof (W3 hd Hh) as Wo.
      assert (V : hd = Vint Int.zero \/ Mem.valid_block m P).
      { inversion SL; subst; [ left; reflexivity | right ]. inversion Wo; subst; assumption. }
      destruct V as [-> | V]; [ constructor | ]. apply (PoolData.pool_node_in P no so m); [ unfold PoolData.SURFS in Hso; lia | exact V | exact Rn | exact SL ].
    + intros b o Ho. destruct (PoolData.pool_surf_in _ _ _ _ _ _ SL Ho) as (os & E & Sl). injection E as -> ->. pose proof (PoolData.slot_in so PoolData.SURFS 48 os ltac:(lia) Sl) as Q.
      apply (roff_sub _ _ _ _ _ _ Rs); [ lia | ]. unfold SURFB. unfold PoolData.SURFS in Q. lia.
Qed.
Let NB : Ple nl (Mem.nextblock m').
Proof. exact (proj1 (proj1 F)). Qed.
Let PM : forall b ofs k p, Plt b nl -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p.
Proof. intros b ofs k p V. exact (proj1 (proj1 (proj2 (proj1 F)) b ofs k p V)). Qed.
Let Km : forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z.
Proof. exact (k_sym MS bm ltac:(vm_compute; reflexivity) Hbm_sym). Qed.
Let Kp : forall ch z, Mem.load ch m' pool z = Mem.load ch m pool z.
Proof. exact (k_sym OLP._gObjectPool pool ltac:(vm_compute; reflexivity) Hp). Qed.

(* ffw *)
Lemma phi_ffw : FfWorld.ffw G bm m'.
Proof.
  destruct Ph as (_ & _ & _ & (_ & (d & FF) & FD) & _). pose proof (FfWorld.ff_HC _ _ _ _ FF) as HC.
  destruct (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Ran)))))) (FfWorld.fw_gp d) HC (FfWorld.ff_HS _ _ _ _ FF)) as (gp' & Inc & HC').
  assert (Hg : forall b, FfWorld.fw_gp d b <> None -> gp' b <> None).
  { intros b N E. destruct (FfWorld.fw_gp d b) as [[b1 d1]|] eqn:Eb; [ rewrite (Inc _ _ _ Eb) in E; discriminate E | exact (N eq_refl) ]. }
  pose proof (wff_RL _ _ (proj2 (proj2 FD)) (FfWorld.ff_W _ _ _ _ FF)) as W1.
  assert (WK : FfWorld.wptr_kept G m m').
  { intros id b I S. apply (k_sym id b); [ | exact S ]. unfold FfWorld.wptr_ids in I. cbn [In] in I. repeat (destruct I as [<- | I]; [ vm_compute; reflexivity | ]). destruct I. }
  assert (Eo : FfWorld.fw_bo d = pool) by (pose proof (FfWorld.ff_Spool _ _ _ _ FF) as X; congruence).
  apply (FfWorld.ffw_rebuild G bm m m' d gp' FF (Ple_trans _ _ _ Hgn NB) NB Hg HC' WK).
  - exact (AnimWorld.Wff_app_l G m' gp' _ _ RL RL_hd (FfWorld.Wff_keep2 G m m' _ NB PM (keep_app _) _ _ Hg W1)).
  - exact (FfWorld.floor_data_keep2 G m m' _ NB PM (keep_app _) _ W1 WK FD).
  - intros ch b z H. unfold FfWorld.ffw_read in H. rewrite Eo in H.
    destruct H as [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | (-> & _)]]]]]; try apply Km; try apply Kp.
    exact (k_sym mario._gMarioAnimsBuf _ ltac:(vm_compute; reflexivity) (FfWorld.ff_S5 _ _ _ _ FF) ch z).
  - apply (FfWorld.ffw_surf_ok_kept G bm m m' d FF). intros; apply Km.
Qed.
Lemma obj_sym : forall mb mo, Mem.load Mint32 m bm 136 = Some (Vptr mb mo) -> mb = pool.
Proof.
  intros mb mo L. destruct Ph as (_ & _ & _ & (_ & (d & FF) & _) & _). pose proof (FfWorld.ff_Lo _ _ _ _ FF) as L1. change FfWorld.FFW_OBJ with 136 in L1.
  pose proof (FfWorld.ff_Spool _ _ _ _ FF) as X. congruence.
Qed.
Lemma phi_hi : HeightInvariant.height_invariant bm NoAActions.R_noA m'.
Proof.
  destruct Ph as ((Hs & c & (H1 & H2 & H3 & H4 & H5 & H6 & bo & oo & H7 & H8) & Hb) & _). split.
  - intros v Hl0. apply Hs. rewrite Km in Hl0. exact Hl0.
  - exists c. split; [ | exact Hb ]. do 6 (split; [ rewrite Km; assumption | ]). exists bo, oo. split; [ rewrite Km; exact H7 | ].
    rewrite (obj_sym bo oo H7) in *. rewrite Kp. exact H8.
Qed.
(* m->floor, when a pointer, is a slot of the surface pool, off the Camera *)
Lemma floor_keep : forall sb so, Mem.load Mint32 m bm WMotRWorld.FLOOR_OFF = Some (Vptr sb so) ->
  Mem.load Mint16signed m sb (Ptrofs.unsigned so) <> None -> Mem.load Mint16signed m' sb (Ptrofs.unsigned so) = Mem.load Mint16signed m sb (Ptrofs.unsigned so).
Proof.
  intros sb so L N. destruct Ph as (_ & _ & _ & (_ & (d & FF) & (_ & _ & PD)) & _). pose proof (FfWorld.ff_Slot _ _ _ _ FF) as Sl.
  destruct PD as (P & no & so0 & NP & (bs & Ss & Ls) & _). destruct (Sl bs P so0 sb so Ss Ls L) as (-> & Q). apply PoolData.slot_in in Q; [ | lia ].
  apply keep_RL.
  - destruct (Mem.load Mint16signed m P (Ptrofs.unsigned so)) eqn:E; [ | destruct (N eq_refl) ]. apply Mem.load_valid_access in E.
    exact (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ E (perm_any_N _))).
  - apply (roff_sub _ _ _ _ _ _ (cam_pool _ 110400 bs P so0 (or_introl eq_refl) Ss Ls NP)); [ lia | ]. cbn [size_chunk]. unfold PoolData.SURFS in Q. lia.
Qed.
Lemma coll_pool : forall mb mo i b o, Mem.load Mint32 m bm 136 = Some (Vptr mb mo) -> 0 <= i < 4 ->
  Mem.load Mint32 m mb (Ptrofs.unsigned mo + 120 + 4 * i) = Some (Vptr b o) -> b = pool.
Proof.
  intros mb mo i b o L Hi Lc. destruct Ph as (_ & _ & _ & (_ & (d & FF) & _) & _). pose proof (FfWorld.ff_Lo _ _ _ _ FF) as L1. change FfWorld.FFW_OBJ with 136 in L1.
  rewrite L in L1. injection L1 as E1 E2. pose proof (FfWorld.ff_Co _ _ _ _ FF i b o Hi) as Q. rewrite <- E1, <- E2 in Q. rewrite (Q Lc). exact (obj_sym mb mo L).
Qed.
Lemma phi_world : wmotr_world bm m'.
Proof.
  destruct Ph as (_ & (_ & _ & Hfl & Hh & Hr & Hq & (mb & mo & s & n & L & Ls & Hs & Ln & Hn & Hc)) & _).
  split; [ exact I | split; [ exact I | ] ]. rewrite !Km. split; [ | split; [ exact Hh | split; [ exact Hr | split; [ exact Hq | ] ] ] ].
  - intros v Lv. destruct (Hfl v Lv) as [-> | (b & o & t & -> & Lt & It)]; [ left; reflexivity | right ].
    exists b, o, t. split; [ reflexivity | split; [ | exact It ] ]. rewrite (floor_keep b o Lv) by congruence. exact Lt.
  - pose proof (obj_sym mb mo L) as Eb. subst mb. exists pool, mo, s, n. rewrite !Km, !Kp. do 5 (split; [ assumption | ]).
    intros i v Hi Lv. rewrite Kp in Lv. destruct (Hc i v Hi Lv) as (b & o & t & -> & Lt & It & Po & Ca).
    assert (b = pool) by (apply (coll_pool pool mo i b o L ltac:(lia)); exact Lv). subst b.
    exists pool, o, t. rewrite Kp. split; [ reflexivity | split; [ exact Lt | split; [ exact It | split ] ] ].
    + intros E. destruct (Po E) as (ba & tp & P1 & P2 & P3 & P4). exists ba, tp. rewrite !Kp. auto.
    + intros E. destruct (Ca E) as (y & Y1 & Y2). exists y. rewrite Kp. auto.
Qed.
Lemma phi_mobj : FrameSplit.mobj_apart bm m'.
Proof.
  destruct Ph as (_ & _ & H & _). intros mb mo L. rewrite Km in L. pose proof (obj_sym mb mo L) as E. subst mb. destruct (H pool mo L) as (H1 & H2 & H3).
  split; [ exact H1 | split ].
  - intros off sb so O L1. rewrite Km in L1. exact (H2 off sb so O L1).
  - intros i b o Hi L1. rewrite Kp in L1. exact (H3 i b o Hi L1).
Qed.
Lemma phi_used : used_ok bm m'.
Proof.
  destruct Ph as (_ & _ & _ & (_ & (d & FF) & _) & U & _). intros a La. rewrite Km in La. destruct (U a La) as (U1 & U2).
  pose proof (FfWorld.ff_Lo _ _ _ _ FF) as Lo. pose proof (obj_sym _ _ Lo) as Eo. rewrite Eo in Lo.
  assert (Ap : forall ub uo, used_apart bm m ub uo -> used_apart bm m' ub uo).
  { intros ub uo A. split; [ exact (proj1 A) | ]. intros mb mo L. rewrite Km in L. exact (proj2 A mb mo L). }
  split.
  - intros I1. destruct (U1 I1) as (ub & uo & Lu & (ba & tp & P1 & P2 & P3 & P4 & P5) & A & (S & PP) & V).
    destruct (PP _ _ Lo) as (Eu & _). subst ub. exists pool, uo. rewrite Km. split; [ exact Lu | split; [ | split; [ exact (Ap _ _ A) | split; [ split; [ exact S | ] | ] ] ] ].
    + exists ba, tp. rewrite !Kp. auto.
    + intros mb mo L. rewrite Km in L. destruct (PP mb mo L) as (E & p & Q1 & Q2). split; [ exact E | ]. exists p. rewrite <- E, Kp, E. exact (conj Q1 Q2).
    + intros v L. rewrite Km in L. exact (V v L).
  - intros I1. destruct (U2 I1) as (ub & uo & Lu & (y & Y1 & Y2) & A & (S & PP)). destruct (PP _ _ Lo) as (Eu & _). subst ub.
    exists pool, uo. rewrite Km. split; [ exact Lu | split; [ exists y; rewrite Kp; auto | split; [ exact (Ap _ _ A) | split; [ exact S | ] ] ] ].
    intros mb mo L. rewrite Km in L. destruct (PP mb mo L) as (E & Q). split; [ exact E | ]. intros i b o Hi L1. rewrite <- E, Kp, E in L1. exact (Q i b o Hi L1).
Qed.
(* lvl_w.  The two pointer pins keep their cells (CamHole.GK) *)
Lemma mcs_same : forall x b, In x [camera._sMarioCamState; camera._sLuigiCamState] -> Genv.find_symbol G x = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0.
Proof.
  intros x b I S. destruct Ran as (_ & _ & _ & _ & (_ & (_ & U) & _) & _).
  apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (s_nl x b S) | ]. intros i _. exists x. split; [ right; exact I | exact S ].
Qed.
Lemma phi_cam : FfWorld.area_w G m -> FfWorld.cam_w G m -> FfWorld.cam_w G m'.
Proof.
  intros AW (C1 & C2 & (P1 & P2 & P3) & BS).
  assert (UG : forall b ch z, Genv.find_symbol G level_update._gCurrentArea = Some b -> Mem.load ch m' b z = Mem.load ch m b z) by (intros b ch z S; exact (k_sym level_update._gCurrentArea b ltac:(vm_compute; reflexivity) S ch z)).
  assert (UD : forall b ch z, Genv.find_symbol G area._gAreaData = Some b -> Mem.load ch m' b z = Mem.load ch m b z) by (intros b ch z S; exact (k_sym area._gAreaData b ltac:(vm_compute; reflexivity) S ch z)).
  assert (UA : forall b ch z, Genv.find_symbol G mario._gMarioAnimsBuf = Some b -> Mem.load ch m' b z = Mem.load ch m b z) by (intros b ch z S; exact (k_sym mario._gMarioAnimsBuf b ltac:(vm_compute; reflexivity) S ch z)).
  assert (UP : forall id n b ch z, In (id, n) FfWorld.cam_pools -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z).
  { intros id n b ch z J S. apply (k_sym id b); [ | exact S ]. destruct J as [J | [J | []]]; injection J as <- _; vm_compute; reflexivity. }
  assert (UN : forall b ch z, Genv.find_symbol G surface_load._sSurfaceNodePool = Some b -> Mem.load ch m' b z = Mem.load ch m b z) by (intros b ch z S; exact (UP _ _ b ch z (or_intror (or_introl eq_refl)) S)).
  destruct Ran as (Cc & _ & _ & _ & (_ & _ & (PV & _) & _) & (bg & Sg & Lg) & (k & T & s & ob & rc & ts & CL0 & _ & Hk & (_ & n & ob' & On & Oo & D)) & _).
  destruct CL0 as (K1 & _ & _ & K4 & _).
  assert (Co : FfWorld.cut_ok ob /\ FfWorld.cut_ok ob').
  { destruct (ld_i _ _ _ _ _ K4) as (b & Sb & Lb). destruct (C1 b Sb) as (n0 & Ln & Hn). rewrite Lb in Ln. injection Ln as ->. split; [ exact Hn | ].
    destruct Oo as [-> | ->]; [ exact Hn | split; discriminate ]. }
  assert (Cn : FfWorld.cut_ok n).
  { destruct On as [On | ->]; [ | exact (proj1 Co) ]. split; intros E; unfold inl in On; rewrite E in On; vm_compute in On; discriminate On. }
  assert (Fin : (exists cu, Mem.load Mint8unsigned m' cb (z0 + 48) = Some (Vint cu) /\ (cu = n \/ cu = Int.repr k))
    /\ ld lp Mint8unsigned CamEffTab.OBJC m' = Some (Vint ob')).
  { destruct D as [(_ & rc' & _ & D) | (_ & r & x & ts' & _ & _ & _ & _ & _ & D)]; destruct D as (D1 & _ & _ & D4 & _); (split; [ | exact D4 ]); eexists; (split; [ exact D1 | ]); [ left; reflexivity | destruct (e_cut x); auto ]. }
  destruct Fin as ((cu & Lcu & Ecu) & Lob).
  split; [ | split; [ | split; [ split; [ | split ] | ] ] ].
  - intros b Sb. exists ob'. split; [ | exact (proj2 Co) ]. rewrite <- Lob. symmetry. exact (CamCut.ld_s lp Mint8unsigned CamEffTab.OBJC m' b Sb).
  - intros ga bad o Sa La. rewrite (UG ga _ _ Sa) in La. destruct (AW ga Sa) as (bad' & o' & Sad & La'). rewrite La in La'. injection La' as <- <-.
    destruct (C2 ga bad o Sa La) as (cb1 & co1 & Lc & Pg & Ab & (n1 & Ln1 & Cn1) & Sz & R3 & RS & TB).
    destruct Cc as (ga1 & bad1 & o1 & Sa1 & La1 & Lc1). assert (ga1 = ga) by congruence. subst ga1. rewrite La in La1. injection La1 as <- <-. rewrite Lc in Lc1. injection Lc1 as -> ->.
    exists cb, co. split; [ rewrite (UD bad _ _ Sad); exact Lc | split; [ exact Pg | split; [ intros ab bt ot S L; rewrite (UA ab _ _ S) in L; exact (Ab ab bt ot S L) | ] ] ].
    split; [ exists cu; split; [ exact Lcu | ] | split; [ exact Sz | split; [ | split ] ] ].
    + destruct Ecu as [-> | ->]; [ exact Cn | ]. change (Mem.load Mint8unsigned m cb (z0 + 48) = Some (Vint (Int.repr k))) in K1. rewrite Ln1 in K1. injection K1 as <-. exact Cn1.
    + intros id k1 bs bp op J S L. rewrite (UP id k1 bs _ _ J S) in L. exact (R3 id k1 bs bp op J S L).
    + intros bs bp op S L. rewrite (UN bs _ _ S) in L. exact (RS bs bp op S L).
    + intros ab bt ot S L. rewrite (UA ab _ _ S) in L. exact (TB ab bt ot S L).
  - intros b Sb bb oo Lb. change GCID with camera._gCamera in Sg. assert (b = bg) by congruence. subst b. rewrite Lg in Lb. injection Lb as <- Eo.
    rewrite Ptrofs.repr_unsigned in Eo. subst oo. exact (FfWorld.cam_cb_unch G m m' cb co (fun ga S => UG ga _ _ S) (fun b ch z S => UD b ch z S) AW Cc).
  - intros x b Ix Sx bb oo Lb. rewrite (mcs_same x b Ix Sx) in Lb. exact (P2 x b Ix Sx bb oo Lb).
  - intros b Sb bb oo Lb. exact (PV camera._gSecondCameraFocus fN b ltac:(vm_compute; reflexivity) Sb _ Lb bb oo eq_refl).
  - intros ab z n0 b o Sa Hin La. rewrite (UA ab _ _ Sa) in La. destruct (BS ab z n0 b o Sa Hin La) as (B1 & B2). split.
    + intros bs bp op S L. rewrite (UN bs _ _ S) in L. exact (B1 bs bp op S L).
    + intros id k1 bs bp op J S L. rewrite (UP id k1 bs _ _ J S) in L. exact (B2 id k1 bs bp op J S L).
Qed.
Lemma phi_lvl : FfWorld.lvl_w G m'.
Proof.
  pose proof Ph as (_ & _ & _ & _ & _ & _ & LW). pose proof (phi_cam (FfWorld.lvl_w_area G m LW) (FfWorld.lvl_w_cam G m LW)) as CM'.
  pose proof LW as LW0. pose proof (FfWorld.lvl_w_tabs G m LW) as TW.
  assert (AD' : FfWorld.aud_w G m') by (destruct Ran as (_ & _ & _ & _ & (_ & _ & (_ & AI) & _) & _); exact (proj2 (AudioInv.aud_w_eq G m') AI)).
  assert (U' : forall id b, Genv.find_symbol G id = Some b -> In id FfWorld.lvl_ids -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z)
    by (intros id b S I; exact (k_sym id b (proj1 (forallb_forall _ _) lvl_off id I) S)).
  assert (TW' : TabDef.TABS G m').
  { apply (TabDef.tabs_keep G m m'); [ | exact TW ]. intros b ch z (t & Ht & Hs). exact (k_sym t b (proj1 (forallb_forall _ _) tab_off t Ht) Hs ch z). }
  exact (lvl_next G m m' U' CM' AD' TW' LW0).
Qed.
Lemma phi_anim : AnimWorld.anim_w G bm m'.
Proof.
  destruct Ph as (_ & _ & _ & (_ & (d & FF) & FD) & _ & (ab & bga & bauc & btab & otab & bt & ot & mb & mo & B & ST) & Lw).
  pose proof B as (Sab & Sga & Sau & L0 & L8 & Lm & Sy & E1 & E2 & E3 & E4 & (E5 & RG) & Z1 & Z2 & Z3 & Pr & T & GA & TA & AC & Hbm).
  pose proof (obj_sym mb mo Lm) as Eb. subst mb.
  assert (Eab : FfWorld.fw_ab d = ab) by (pose proof (FfWorld.ff_S5 _ _ _ _ FF) as X; congruence).
  assert (Ebt : FfWorld.fw_bt d = bt /\ FfWorld.fw_ot d = ot) by (pose proof (FfWorld.ff_Lb _ _ _ _ FF) as X; rewrite Eab, L8 in X; injection X as -> ->; auto).
  assert (Ebo : FfWorld.fw_bo d = pool /\ FfWorld.fw_oo d = mo)
    by (pose proof (FfWorld.ff_Lo _ _ _ _ FF) as X; change FfWorld.FFW_OBJ with 136 in X; rewrite Lm in X; injection X as -> ->; auto).
  destruct Ebt as (Ebt & Eot). destruct Ebo as (Ebo & Eoo).
  pose proof (wff_RL _ _ (proj2 (proj2 FD)) (FfWorld.ff_W _ _ _ _ FF)) as W1.
  assert (Kab : forall ch z, Mem.load ch m' ab z = Mem.load ch m ab z) by exact (k_sym mario._gMarioAnimsBuf ab ltac:(vm_compute; reflexivity) Sab).
  (* the table and the buffer are off the Camera *)
  assert (Ap : roff RL btab (Ptrofs.unsigned otab) AnimData.TABSZ /\ roff RL bt (Ptrofs.unsigned ot) AnimData.BUFSZ).
  { destruct (proj1 Ran) as (ga & a & o1 & Sa & La & Lc). destruct (proj1 (proj2 (FfWorld.lvl_w_cam _ _ Lw)) ga a o1 Sa La) as (cb1 & co1 & Lc1 & _ & Ab & _ & _ & _ & _ & TB).
    rewrite Lc in Lc1. injection Lc1 as <- <-. pose proof (Ab ab bt ot Sab L8) as X8. pose proof (TB ab btab otab Sab L0) as X0.
    split; apply roff_RL; (split; [ intros X; destruct (fpl_inv _ X) as (y & _ & Sx); destruct (Sy y _ Sx) as (N1 & N2); first [ exact (N1 eq_refl) | exact (N2 eq_refl) ] | ]).
    - destruct X0 as [X | X]; [ left; exact X | right ]. unfold FfWorld.CAM_SZ in X. unfold cf_SZ. lia.
    - destruct X8 as [X | X]; [ left; exact X | right ]. unfold FfWorld.CAM_SZ in X. unfold cf_SZ. lia. }
  destruct Ap as (At & Abf).
  assert (Ntab : roff (FfWorld.ff_rl_of bm d ++ RL) btab (Ptrofs.unsigned otab) AnimData.TABSZ).
  { apply (proj2 (roff_app _ _ _ _ _ RL_hd)). split; [ | exact At ]. apply (AnimKeep.tab_roff G bm m d bga bauc btab otab FF). rewrite Eab, Ebt, Eot, Ebo, Eoo. exact B. }
  assert (Nga : ~ rblk (FfWorld.ff_rl_of bm d ++ RL) bga).
  { intros (o & X). apply in_app_or in X as [X | X].
    - refine (FfWorld.ffw_rl_not_sym G bm m d _ bga FF Sga ltac:(vm_compute; reflexivity) _ _ _ (ex_intro _ o X)).
      + exact (AnimKeep.symne_ids G _ _ _ _ Sga Hbm eq_refl).
      + rewrite Ebo. exact (AnimKeep.symne_ids G _ _ _ _ Sga Hp eq_refl).
      + rewrite Ebt. exact (proj2 (Sy _ _ Sga)).
    - unfold RL in X. apply in_app_or in X as [X | X].
      + exact (sym_fpl game_init._gMarioAnims bga ltac:(vm_compute; reflexivity) Sga (ex_intro _ o X)).
      + destruct X as [X | [X | []]]; [ injection X as X _; exact (s_cb _ _ Sga (eq_sym X)) | discriminate X ]. }
  exists ab, bga, bauc, btab, otab, bt, ot, pool, mo. split.
  - exact (AnimWorld.anim_base_keep G bm m m' _ _ ab bga bauc btab otab bt ot pool mo B W1 Ntab Nga NB PM (keep_app _) (Km _ _) (Kab _ _) (Kab _ _) (Km _ _) (Km _ _)).
  - intros a La Ia. rewrite Km in La. apply (AnimWorld.anim_st_keep m m' ab bga bt ot pool mo (ST a La Ia)); [ apply Kab | intros; apply Kp | ].
    intros k rel ch v Ik I. pose proof (LoadPhi.bfit_ok k rel ch v Ik I) as Q. apply keep_RL.
    + apply (Mem.perm_valid_block m bt (Ptrofs.unsigned ot) Cur Readable). apply Pr. unfold AnimData.BUFSZ. lia.
    + apply (roff_sub _ _ _ _ _ _ Abf); lia.
Qed.
Theorem phi_keep : RenderKeep.phiw lp bm m'.
Proof. exact (conj phi_hi (conj phi_world (conj phi_mobj (conj phi_ffw (conj phi_used (conj phi_anim phi_lvl)))))). Qed.
End PHI.

Theorem cam_phi : forall m m', LevelFlank.cam_step lp m m' -> RenderKeep.phiw lp bm m -> HH Se m ->
  RenderKeep.phiw lp bm m'.
Proof.
  intros m m' Cs Ph H.
  assert (X : exists cb co, cam_ran lp m m' cb co) by (eapply CamKeep.cam_run; eassumption). destruct X as (cb & co & X). exact (phi_keep m m' cb co Ph X).
Qed.
Theorem cam_ow : forall m m', LevelFlank.cam_step lp m m' -> HH Se m -> mem_ok_lp bm MWF m -> RenderKeep.phiw lp bm m -> ObjWorld.obj_w G bm m -> ObjWorld.obj_w G bm m'.
Proof.
  intros m m' Cs H Ok Ph O. pose proof (phiw_next lp bm m Ph) as Hgn.
  assert (Hfp : CamRows.cam_fp lp m m') by (eapply CamStep.cam_foot; try eassumption; exact (conj Ok (conj Ph O))).
  refine (PollKeep.obj_w_unch_s m m' G bm (CamRows.cam_ow_globals lp m m' Hfp Hgn) (CamRows.cam_surf_keep lp m m' Hfp Hgn) _ (CamRows.cam_scr_globals lp m m' Hfp Hgn) O).
  intros z _. eapply CamKeep.cam_mario; eassumption.
Qed.
Theorem post_cut : LevelKeep.uc_keeps lp bm MWF SafeB -> forall m m', LevelFlank.level_post_call lp m m' ->
  mem_ok_lp bm MWF m -> RenderKeep.phiw lp bm m -> ObjWorld.obj_w G bm m -> HH Se m ->
  mem_ok_lp bm MWF m' /\ RenderKeep.phiw lp bm m' /\ ObjWorld.obj_w G bm m'.
Proof.
  intros Huc m m' C Ok Ph O H.
  destruct (linkorder_resolves_symbol lp level_update.prog level_update._sCurrPlayMode _ (linked12_LO_lvl lp H12) ltac:(vm_compute; reflexivity)) as (bp & Hbp).
  destruct (LvlSave.post_save lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hfloor bp Hbp (HH Se) m m' Huc
              (fun a b Cs Q P => cam_phi a b Cs P Q)
              ltac:(intros m1 N1 _; eapply CamStep.hud_HH; try eassumption; exact (conj Ok (conj Ph O))) C Ok Ph)
    as (m1 & m2 & S1 & H1 & Ok1 & Ph1 & Cs & _ & _ & _ & F2 & Ok' & Ph').
  split; [ exact Ok' | split; [ exact Ph' | ] ].
  assert (O1 : ObjWorld.obj_w G bm m1) by (eapply CamStep.nx_ow; eassumption).
  exact (PollKeep.fx_obj_w lp bm Hbm_sym LevelGvars.level_gvars m2 m'
    (RenderKeep.avoid_of PollKeep.ow_ids LevelGvars.level_gvars ltac:(vm_compute; reflexivity)) ltac:(vm_compute; reflexivity)
    (RenderKeep.avoid_of (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) LevelGvars.level_gvars ltac:(vm_compute; reflexivity)) F2
    (cam_ow m1 m2 Cs H1 Ok1 Ph1 O1)).
Qed.
End CPHI.
