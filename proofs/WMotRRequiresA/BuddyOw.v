(* BuddyOw.v -- the object invariant obj_w after the buddy's whole update, at a memory that has the old nextblock and permissions and differs   *)
(* from the old one only in BuddyReal.WB: once his script's cells move (ghost memory gV, ObjVmSwap), then the rest (FreeHole.obj_w_free_b).     *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight Memory Maps Globalenvs.
From SM64.Generated Require level_update mario object_list_processor behavior_script surface_load.
From SM64.Proofs Require Import RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM WMotRWorld SurfXf.
From SM64.Proofs.WMotRRequiresA Require BhvStep ObjWorld ObjFamily PollKeep ObjVmSwap FreeHole GsfrKeep MarioSplice ObjExit BuddyReal BuddyPhi StarKeep BuddyUpd.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module OW := ObjWorld.
Module PK := PollKeep.
Module OLP := object_list_processor.
Notation BUDS := OW.TEXTS.
Definition WS : list ident := BuddyReal.BQ ++ BuddyReal.BV.
Definition offs : list ident := WS ++ [OLP._gObjectPool; level_update._gMarioStates].
Lemma ow_off : forallb (fun id => orb (existsb (Pos.eqb id) PK.ow_xc) (negb (existsb (Pos.eqb id) offs))) PK.ow_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma scr_off : forallb (fun id => negb (existsb (Pos.eqb id) offs)) (map v_s vm_tab ++ OW.BH3) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma sf_off : forallb (fun id => negb (existsb (Pos.eqb id) offs)) OW.surf_gids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_run : forall s, In s OW.sp_scripts \/ In s OW.sink_ids \/ s = OW.REDS -> s <> BUDS.
Proof.
  assert (A : forallb (fun s => negb (Pos.eqb s BUDS)) (OW.sp_scripts ++ OW.sink_ids ++ [OW.REDS]) = true) by (vm_compute; reflexivity).
  intros s H. assert (I : In s (OW.sp_scripts ++ OW.sink_ids ++ [OW.REDS])) by (rewrite !in_app_iff; cbn [In]; intuition auto).
  apply Pos.eqb_neq, negb_true_iff. exact (proj1 (forallb_forall _ _) A s I).
Qed.

Section K.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm pool : block) (k0 : Z) (m0 Y : mem).
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Notation oo := (k0 * OW.OSZ).
Notation WB := (BuddyReal.WB lp pool bm k0).
Hypothesis Nx : Ple (Genv.genv_next G) (Mem.nextblock m0).
Hypothesis Fr : fr WB m0 Y.
Hypothesis NB : Mem.nextblock Y = Mem.nextblock m0.
Hypothesis PM : forall b o k p, Mem.valid_block m0 b -> (Mem.perm Y b o k p <-> Mem.perm m0 b o k p).
Hypothesis Hin : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m0 pool la = Some rs -> In k0 (concat rs).
Variables st0 st1 : vst.
(* as a bare `In _ vm_tab` the declaration itself runs out of time *)
Hypothesis Is : Forall (fun s => In s vm_tab) [st0; st1].
Hypothesis E0 : v_s st0 = BUDS.
Hypothesis E1 : v_s st1 = BUDS.
Hypothesis V0 : BhvStep.Vo lp pool oo m0 st0.
Hypothesis V1 : BhvStep.Vo lp pool oo Y st1.
Hypothesis HTy : Mem.load Mint32 Y pool (oo + O_INTERACT_TYPE) = Mem.load Mint32 m0 pool (oo + O_INTERACT_TYPE)
  \/ Mem.load Mint32 Y pool (oo + O_INTERACT_TYPE) = Some (Vint (Int.repr INTERACT_TEXT)).
Hypothesis M128 : Mem.load Mint32 Y bm 128 = Mem.load Mint32 m0 bm 128 \/ exists v, Mem.load Mint32 Y bm 128 = Some v /\ OW.slot_ptr pool v.
Hypothesis M12 : forall a, Mem.load Mint32 Y bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
  Mem.load Mint32 m0 bm 12 = Some (Vint a) /\ Mem.load Mint32 Y bm 128 = Mem.load Mint32 m0 bm 128.
Hypothesis Ow0 : OW.obj_w G bm m0.

Notation gV := (MarioSplice.splice m0 Y pool (oo + 460) 42).
Notation VR := (fun b z => b = pool /\ oo + 460 <= z < oo + 502).
Let gva : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b := fun id b S => Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Nx.
Let sne : forall x y b c, Genv.find_symbol G x = Some b -> Genv.find_symbol G y = Some c -> x <> y -> b <> c.
Proof. intros x y b c A B N ->. exact (N (Genv.genv_vars_inj _ _ _ A B)). Qed.
Lemma none : forall m1 ch b z, Mem.nextblock m1 = Mem.nextblock m0 -> ~ Mem.valid_block m0 b -> Mem.load ch m1 b z = None.
Proof. intros m1 ch b z N V. destruct (Mem.load ch m1 b z) eqn:L; [ exfalso; apply V; unfold Mem.valid_block; rewrite <- N; exact (load_valid _ _ _ _ _ L) | reflexivity ]. Qed.
(* gV against the old memory *)
Lemma g_old : forall ch b z, (b <> pool \/ z + size_chunk ch <= oo + 460 \/ oo + 502 <= z) -> Mem.load ch gV b z = Mem.load ch m0 b z.
Proof.
  intros ch b z H. destruct (plt b (Mem.nextblock m0)) as [V | V]; [ | rewrite !none by first [ exact V | reflexivity ]; reflexivity ].
  apply (fr_load _ m0 gV ch b z (MarioSplice.spl_fr m0 Y pool (oo + 460) 42) V). intros i Hi (-> & R). change (Z.of_nat 42) with 42 in R. destruct H as [H | H]; [ exact (H eq_refl) | lia ].
Qed.
(* and against Y *)
Lemma g_un : Mem.unchanged_on (fun b z => VR b z \/ Mem.valid_block m0 b /\ ~ WB b z) gV Y.
Proof.
  constructor.
  - rewrite NB. apply Ple_refl.
  - intros b o k p _ V. exact (iff_sym (PM b o k p V)).
  - intros b o H Pr. assert (D : VR b o \/ ~ VR b o).
    { destruct (peq b pool) as [E | N]; [ | right; intros (E & _); exact (N E) ]. destruct (Z_le_dec (oo + 460) o); [ | right; intros (_ & R); lia ].
      destruct (Z_lt_dec o (oo + 502)); [ left; split; [ exact E | lia ] | right; intros (_ & R); lia ]. }
    destruct D as [R | R].
    + destruct R as (-> & R). symmetry. exact (MarioSplice.spl_in m0 Y pool (oo + 460) 42 o ltac:(change (Z.of_nat 42) with 42; lia)).
    + destruct H as [H | H]; [ destruct (R H) | ].
      transitivity (ZMap.get o ((Mem.mem_contents m0) !! b)).
      * exact (Mem.unchanged_on_contents _ _ _ (proj2 Fr) b o H Pr).
      * symmetry. destruct (peq b pool) as [-> | N].
        -- cbn [MarioSplice.splice Mem.mem_contents]. rewrite PMap.gss. apply Mem.setN_outside. rewrite Mem.getN_length. change (Z.of_nat 42) with 42. lia.
        -- cbn [MarioSplice.splice Mem.mem_contents]. rewrite PMap.gso by exact N. reflexivity.
Qed.
Lemma g_new : forall ch b z, (forall i, z <= i < z + size_chunk ch -> VR b i \/ ~ WB b i) -> Mem.load ch Y b z = Mem.load ch gV b z.
Proof.
  intros ch b z H. destruct (plt b (Mem.nextblock m0)) as [V | V]; [ | rewrite !none by first [ exact V | exact NB | reflexivity ]; reflexivity ].
  apply (Mem.load_unchanged_on_1 _ _ _ ch b z g_un V). intros i Hi. destruct (H i Hi) as [K | K]; [ left; exact K | right; exact (conj V K) ].
Qed.
Lemma g_vm : forall ch z, oo + 460 <= z -> z + size_chunk ch <= oo + 502 -> Mem.load ch gV pool z = Mem.load ch Y pool z.
Proof. intros ch z A B. symmetry. apply g_new. intros i Hi. left. split; [ reflexivity | lia ]. Qed.
Lemma off_wb : forall id b z, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) offs = false -> ~ WB b z.
Proof.
  intros id b z S N W. assert (N' : ~ In id offs) by (intros I; assert (T : existsb (Pos.eqb id) offs = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]); congruence).
  assert (Q : exists x, In x offs /\ Genv.find_symbol G x = Some b).
  { unfold offs, WS. destruct W as [(-> & _) | [(x & I & Sx) | [(x & I & Sx) | (-> & _)]]].
    - exists OLP._gObjectPool. rewrite in_app_iff. cbn [In]. auto.
    - exists x. rewrite !in_app_iff. auto.
    - exists x. rewrite !in_app_iff. auto.
    - exists level_update._gMarioStates. rewrite in_app_iff. cbn [In]. auto. }
  destruct Q as (x & I & Sx). rewrite (Genv.genv_vars_inj _ _ _ S Sx) in N'. exact (N' I).
Qed.
Lemma gl_new : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) offs = false -> forall ch z, Mem.load ch Y b z = Mem.load ch gV b z.
Proof. intros id b S N ch z. apply g_new. intros i _. right. exact (off_wb id b i S N). Qed.
Lemma up_new : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch Y b z = Mem.load ch gV b z.
Proof.
  intros b Hb ch z. apply g_new. intros i _. right. intros W.
  assert (A : forall id, Genv.find_symbol G id = Some b -> False) by (intros id Hs; exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) Hb))).
  destruct W as [(-> & _) | [(x & _ & Sx) | [(x & _ & Sx) | (-> & _)]]]; eauto.
Qed.
Lemma wb_pool : forall z, WB pool z -> exists d, BuddyReal.ownw d /\ z = oo + d.
Proof.
  intros z [(_ & H) | [(x & I & S) | [(x & I & S) | (E & _)]]]; [ exact H | exfalso .. ].
  - rewrite (Genv.genv_vars_inj _ _ _ S Hp) in I. vm_compute in I. repeat (destruct I as [I | I]; [ discriminate I | ]). exact I.
  - rewrite (Genv.genv_vars_inj _ _ _ S Hp) in I. vm_compute in I. repeat (destruct I as [I | I]; [ discriminate I | ]). exact I.
  - exact (sne _ _ _ _ Hp Hbm ltac:(vm_compute; discriminate) E).
Qed.
Lemma wb_ms : forall z, WB bm z -> BuddyReal.mscl z.
Proof.
  intros z [(E & _) | [(x & I & S) | [(x & I & S) | (_ & H)]]]; [ exfalso .. | exact H ].
  - exact (sne _ _ _ _ Hbm Hp ltac:(vm_compute; discriminate) E).
  - rewrite (Genv.genv_vars_inj _ _ _ S Hbm) in I. vm_compute in I. repeat (destruct I as [I | I]; [ discriminate I | ]). exact I.
  - rewrite (Genv.genv_vars_inj _ _ _ S Hbm) in I. vm_compute in I. repeat (destruct I as [I | I]; [ discriminate I | ]). exact I.
Qed.
Lemma gm_ms : forall ch z, Mem.load ch gV bm z = Mem.load ch m0 bm z.
Proof. intros ch z. apply g_old. left. exact (sne _ _ _ _ Hbm Hp ltac:(vm_compute; discriminate)). Qed.
Lemma i0 : In st0 vm_tab. Proof. inversion Is; subst. assumption. Qed.
Lemma i1 : In st1 vm_tab. Proof. inversion Is as [| x l _ H]; subst. inversion H; subst. assumption. Qed.
Lemma vg : BhvStep.Vo lp pool oo gV st1.
Proof. exact (BuddyUpd.vo_cells lp pool k0 Y gV st1 i1 g_vm V1). Qed.
Lemma cmdg : exists bs o, Genv.find_symbol G BUDS = Some bs /\ Mem.load Mint32 gV pool (oo + OW.O_CMD) = Some (Vptr bs o).
Proof. destruct vg as ((b & S & L) & _). rewrite E1 in S. exists b. eexists. exact (conj S L). Qed.
Lemma cmd_one : forall s b o, Genv.find_symbol G s = Some b -> OW.ld32 gV pool (oo + OW.O_CMD) = Some (Vptr b o) -> s = BUDS.
Proof. intros s b o S L. unfold OW.ld32 in L. rewrite StarKeep.CM.load_eq in L. destruct cmdg as (bs & o1 & Sb & L1). rewrite L1 in L. injection L as <- _. exact (Genv.genv_vars_inj _ _ _ S Sb). Qed.
Lemma run_no : forall s, s <> BUDS -> OW.runs G pool gV k0 s = false.
Proof.
  intros s N. destruct (OW.runs G pool gV k0 s) eqn:R; [ exfalso | reflexivity ]. unfold OW.runs in R.
  destruct (OW.ld32 gV pool (oo + OW.O_CMD)) as [[| | | | | b o] |] eqn:L; try discriminate R. exact (N (cmd_one s b o (OW.sym_is_sound _ _ _ R) L)).
Qed.
Lemma run_b : OW.runs G pool gV k0 BUDS = true.
Proof. destruct cmdg as (bs & o & S & L). unfold OW.runs, OW.ld32. rewrite StarKeep.CM.load_eq, L. unfold OW.sym_is. rewrite S. apply Pos.eqb_refl. Qed.

Lemma vo_at : forall m st, BhvStep.Vo lp pool oo m st -> OW.vm_at G pool m k0 st.
Proof. intros m st (A & B & C). split; [ exact A | split; [ exact B | exact C ] ]. Qed.
Lemma g_sl : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> (k <> k0 \/ off + size_chunk ch <= 460 \/ 502 <= off) ->
  Mem.load ch gV pool (k * OW.OSZ + off) = Mem.load ch m0 pool (k * OW.OSZ + off).
Proof. intros ch k off A B C. apply g_old. right. unfold OW.OSZ in *. pose proof (size_chunk_pos ch). lia. Qed.
Lemma g_kv : forall ch k off, (96 <= off \/ (4 <= off /\ off + size_chunk ch <= 16) \/ (0 <= off /\ off + size_chunk ch <= 2)) -> off + size_chunk ch <= OW.OSZ ->
  (off + size_chunk ch <= 532 \/ 536 <= off) -> OW.ccl off (off + size_chunk ch) -> (k <> k0 \/ ObjVmSwap.vmc off (off + size_chunk ch)) ->
  Mem.load ch gV pool (k * OW.OSZ + off) = Mem.load ch m0 pool (k * OW.OSZ + off).
Proof.
  intros ch k off O B _ _ C. pose proof (size_chunk_pos ch). unfold ObjVmSwap.vmc in C. change ObjVmSwap.OW.O_CMD with 460 in C. change ObjVmSwap.OW.O_STK with 468 in C.
  apply g_sl; [ lia | exact B | destruct C as [C | C]; [ left; exact C | right; lia ] ].
Qed.
Lemma g_rings : forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings gV pool la = OW.rings m0 pool la.
Proof.
  intros la S. apply (ObjVmSwap.rings_v m0 gV pool k0 g_kv). intros z. unfold OW.ld32. rewrite !StarKeep.CM.load_eq. apply g_old. left.
  exact (sne _ _ _ _ S Hp ltac:(vm_compute; discriminate)).
Qed.
Theorem ow_ghost : OW.obj_w G bm gV.
Proof.
  assert (Gl : forall id b, Genv.find_symbol G id = Some b -> id <> OLP._gObjectPool -> forall ch z, Mem.load ch gV b z = Mem.load ch m0 b z)
    by (intros id b S N ch z; apply g_old; left; exact (sne _ _ _ _ S Hp N)).
  assert (Up : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch gV b z = Mem.load ch m0 b z).
  { intros b Hb ch z. apply g_old. left. intros ->. exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) Hb)). }
  pose proof g_sl as LP.
  pose proof (vo_at m0 st0 V0) as A0. pose proof (vo_at gV st1 vg) as A1.
  assert (HQ : ObjFamily.Qfam (v_s st0) st1).
  { rewrite E0. split; [ rewrite E1; reflexivity | rewrite E1; split; [ | split; [ intros E; vm_compute in E; discriminate E | ] ] ].
    - apply (GsfrKeep.ex_in OW.TEXTS OW.live_bhvs). vm_compute. reflexivity.
    - intros I. exact (no_run _ (or_intror (or_introl I)) eq_refl). }
  refine (ObjVmSwap.obj_w_vm_swap m0 gV G pool k0 _ st0 st1 i1 A0 A1 HQ (or_introl _) Hp bm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ow0).
  - exact g_kv.
  - intros ch. apply LP; [ vm_compute; discriminate | destruct ch; vm_compute; discriminate | right; left; destruct ch; vm_compute; discriminate ].
  - intros E. rewrite E1 in E. vm_compute in E. discriminate E.
  - intros _ b o S L. pose proof (cmd_one _ b o S L) as E. vm_compute in E. discriminate E.
  - intros _. apply OW.lid_at_mk. intros b o S L. pose proof (cmd_one _ b o S L) as E. vm_compute in E. discriminate E.
  - split; intros b o S L; [ pose proof (cmd_one OW.BOXS b o S) as E | pose proof (cmd_one OW.LIDS b o S) as E ]; unfold OW.ld32 in E; rewrite StarKeep.CM.load_eq in E; specialize (E L); vm_compute in E; discriminate E.
  - intros _. apply LP; [ vm_compute; discriminate | vm_compute; discriminate | right; left; vm_compute; discriminate ].
  - intros id b I X S. apply (Gl id b S). intros ->. vm_compute in X. discriminate X.
  - intros p S. rewrite Hp in S. injection S as <-.
    assert (Cl : OW.cls_surf_at G pool m0 m0).
    { destruct Ow0 as (p1 & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & _ & _ & _ & _ & _ & _ & C). rewrite Hp in S1. injection S1 as <-. exact (proj2 (OW.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ C)). }
    assert (Sg : forall id b, In id OW.surf_gids -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch gV b z = Mem.load ch m0 b z).
    { intros id b I S. apply (Gl id b S). intros ->. pose proof (proj1 (forallb_forall _ _) sf_off _ I) as Q. vm_compute in Q. discriminate Q. }
    split.
    + intros Cso. apply (GsfrKeep.surf_obj_own G pool m0 gV); [ exact Sg | exact Up | | exact Cl | exact Cso ].
      intros k j _ _ Hj. assert (Hj' : 35 <= j <= 37) by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
      rewrite <- Z.add_assoc. apply LP; unfold RAW_OFF, OW.OSZ; cbn [size_chunk]; lia.
    + intros mv. apply (OW.cls_surf_ext G pool m0 gV mv); [ exact Sg | ]. intros P ? ? HPd _ _ ch z _. exact (Up P HPd ch z).
  - intros (a & H & Ha). exists a. split; [ | exact Ha ]. apply (PK.gcell_K m0 gV); [ | exact H ]. intros b S. apply (Gl _ b S). vm_compute. discriminate.
  - intros z _. exact (gm_ms Mint32 z).
  - intros s b I S. exact (Gl s b S (proj2 (ObjExit.scr_ids_ne3 s I))).
  - intros rs H k Hk. destruct (H k Hk) as (n & L & R). exists n. split; [ | exact R ]. rewrite <- L. apply LP; [ vm_compute; discriminate | vm_compute; discriminate | right; left; vm_compute; discriminate ].
  - intros gmo S H k Hk L i Hi. rewrite (Gl _ gmo S ltac:(vm_compute; discriminate)) in L. destruct (H k Hk L i Hi) as (v & Lv & Sv). exists v. split; [ | exact Sv ].
    rewrite <- Lv, <- !Z.add_assoc. change ObjVmSwap.OW.O_COLLS with 120. apply LP; [ lia | cbn [size_chunk]; unfold OW.OSZ; lia | right; left; cbn [size_chunk]; lia ].
  - intros gmo _. apply OW.lst_same; [ intros k i _ Hi; rewrite <- !Z.add_assoc; change OW.O_COLLS with 120; apply LP; [ lia | cbn [size_chunk]; unfold OW.OSZ; lia | right; left; cbn [size_chunk]; lia ]
      | intros k _; apply LP; [ vm_compute; discriminate | vm_compute; discriminate | right; left; vm_compute; discriminate ] ].
  - intros k. split; [ | split ]; (apply LP; [ vm_compute; discriminate | vm_compute; discriminate | right; left; vm_compute; discriminate ]).
  - intros k _. apply LP; [ vm_compute; discriminate | vm_compute; discriminate | right; left; vm_compute; discriminate ].
Qed.

Theorem ow_after : OW.obj_w G bm Y.
Proof.
  assert (LP : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> (k <> k0 \/ FreeHole.win off (off + size_chunk ch) \/ 276 <= off /\ off + size_chunk ch <= 288 \/ 520 <= off /\ off + size_chunk ch <= 528) ->
    Mem.load ch Y pool (k * OW.OSZ + off) = Mem.load ch gV pool (k * OW.OSZ + off)).
  { intros ch k off A B C. apply g_new. intros i Hi. destruct (Z.eq_dec k k0) as [-> | N].
    - destruct C as [C | C]; [ destruct (C eq_refl) | ]. destruct (Z_le_dec 460 off) as [L | L]; [ destruct (Z_le_dec (off + size_chunk ch) 502) as [R | R] | ].
      + left. split; [ reflexivity | lia ].
      + right. intros W. destruct (wb_pool i W) as (d & D & ->). unfold BuddyReal.ownw, BuddyReal.ownb, FreeHole.win in *. lia.
      + right. intros W. destruct (wb_pool i W) as (d & D & ->). unfold BuddyReal.ownw, BuddyReal.ownb, FreeHole.win in *. lia.
    - right. intros W. destruct (wb_pool i W) as (d & D & ->). unfold BuddyReal.ownw, BuddyReal.ownb, OW.OSZ in *. lia. }
  assert (Sf : forall id b, In id OW.surf_gids -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch Y b z = Mem.load ch gV b z).
  { intros id b I S. exact (gl_new id b S (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) sf_off id I))). }
  assert (LM : forall z, ~ (4 <= z + 3 /\ z < 8) -> ~ (12 <= z + 3 /\ z < 20) -> ~ (24 <= z + 3 /\ z < 32) -> ~ (128 <= z + 3 /\ z < 132) -> Mem.load Mint32 Y bm z = Mem.load Mint32 gV bm z).
  { intros z A B C D. apply g_new. intros i Hi. right. intros W. pose proof (wb_ms i W) as M. unfold BuddyReal.mscl in M. cbn [size_chunk] in Hi. lia. }
  refine (FreeHole.obj_w_free_b gV Y G pool k0 _ _ _ _ _ _ Hp bm _ _ _ _ _ _ _ _ _ ow_ghost).
  - intros ch k off A B C. apply LP; [ exact A | exact B | destruct C as [C | C]; [ left; exact C | right; left; exact C ] ].
  - apply run_no. exact (no_run _ (or_intror (or_intror eq_refl))).
  - intros s Hs. exact (run_no s (no_run s (or_introl Hs))).
  - intros s Hs. exact (run_no s (no_run s (or_intror (or_introl Hs)))).
  - assert (O : Mem.load Mint32 gV pool (oo + O_INTERACT_TYPE) = Mem.load Mint32 m0 pool (oo + O_INTERACT_TYPE)) by (apply g_old; right; left; change O_INTERACT_TYPE with 304; cbn [size_chunk]; lia).
    destruct HTy as [E | E]; [ left; rewrite E, O; reflexivity | right ]. eexists. split; [ exact E | ].
    split; [ vm_compute; tauto | split; [ vm_compute; discriminate | split; [ vm_compute; discriminate | intros _; exact run_b ] ] ].
  - left. apply LP; [ vm_compute; discriminate | vm_compute; discriminate | right; right; right; change OW.O_BHV with 524; cbn [size_chunk]; lia ].
  - intros id b I X S. pose proof (proj1 (forallb_forall _ _) ow_off id I) as Q. cbv beta in Q. change FreeHole.PK.ow_xc with PK.ow_xc in X. rewrite X in Q. exact (gl_new id b S (proj1 (negb_true_iff _) Q)).
  - intros Cso Cls. apply (GsfrKeep.surf_obj_own G pool gV Y); [ exact Sf | exact up_new | | exact Cls | exact Cso ].
    intros k j _ _ Hj. assert (Hj' : 35 <= j <= 37) by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
    rewrite <- Z.add_assoc. apply LP; unfold RAW_OFF, OW.OSZ; cbn [size_chunk]; lia.
  - intros mv. apply (OW.cls_surf_ext G pool gV Y mv); [ exact Sf | ]. intros P ? ? HPd _ _ ch z _. exact (up_new P HPd ch z).
  - intros (a & H & Ha). exists a. split; [ | exact Ha ]. apply (PK.gcell_K gV Y); [ | exact H ]. intros b S. apply (gl_new _ b S). vm_compute. reflexivity.
  - intros z Hz. apply LM; destruct Hz as [-> | Hz]; try (vm_compute; intros (A & B); first [ exact (A eq_refl) | discriminate B ]); cbn [In] in Hz; lia.
  - intros z Hz. destruct (Z.eq_dec z 128) as [-> | N]; [ | left; apply LM; cbn [In] in Hz; lia ]. rewrite gm_ms. exact M128.
  - intros a L U. rewrite !gm_ms. exact (M12 a L U).
  - intros s b I S. exact (gl_new s b S (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) scr_off s I))).
  - intros la rs S R. apply (Hin la rs S). rewrite <- (g_rings la S). exact R.
Qed.
End K.
