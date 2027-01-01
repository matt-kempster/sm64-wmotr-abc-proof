(* Copy of DryRestPost.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryRestPost.v's own mask has the bit. *)
(* FireRestPost.v -- FireRow's rows beside the dispatch: mario_handle_special_floors (fl_row), the six calls after it (post_row), *)
(* play_infinite_stairs_music (any_row) and the two stores in Mario's object (blk_row). *)
(* By FireCk's check, but: set_submerged_cam_preset_and_spawn_bubbles sets PARTICLE_BUBBLE in a submerged action only (NaSplit.ssc_mem), *)
(* and update_mario_info_for_cam copies m->action, which the check does not know to be a number (its frame, as in EmaCalls.stay_cam). *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update object_list_processor mario interaction sound_init.
From SM64.Proofs Require Import MarioModel.AudioBodies AGates SymbolicLinking ActionValueFrame RealFrameValue RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked HeightInvariant WMotRWorld NoAActions FrameCalls FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld ProRows BodyFrame NaSplit.
From SM64.Proofs.WMotRRequiresA Require AnimWorld AnimKeep AudioInv FpuFloor.
From SM64.Proofs.WMotRRequiresA.Unwired Require FireCk FireSound FireInt FirePf.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module C := FireCk.
Module I := FireInt.

Definition chk4 : list ident := [mario._sink_mario_in_quicksand; mario._squish_mario_model; mario._update_mario_health; mario._mario_update_hitbox_and_cap_model].
Definition CR : list (ident * list C.av) := Eval vm_compute in
  let '(_, done, _, _) := C.go C.RET C.SP 3000 (map (fun f => (f, [C.AP 0])) (mario._mario_handle_special_floors :: chk4)) [] [] [] in done.
Lemma cr_ok : C.closed CR = true /\ forallb (fun c => negb (C.memi (fst c) C.vecs) || C.dst_ok (snd c)) CR = true
  /\ forallb (fun f => existsb (C.ceq (f, [C.AP 0])) CR) (mario._mario_handle_special_floors :: chk4) = true.
Proof. split; [ | split ]; vm_compute; reflexivity. Qed.
Lemma cr_in : forall f, In f (mario._mario_handle_special_floors :: chk4) -> In (f, [C.AP 0]) CR.
Proof. intros f H. exact (I.ex_in _ _ (proj1 (forallb_forall _ _) (proj2 (proj2 cr_ok)) f H)). Qed.
Lemma posts_eq : flat_map (fun o => match o with OCall f => [f] | _ => [] end) (obls_ofw (p_suf EP)) =
  [mario._sink_mario_in_quicksand; mario._squish_mario_model; mario._set_submerged_cam_preset_and_spawn_bubbles; mario._update_mario_health; mario._update_mario_info_for_cam; mario._mario_update_hitbox_and_cap_model].
Proof. vm_compute. reflexivity. Qed.

Lemma posts_in : forall f, In (OCall f) (obls_ofw (p_suf EP)) -> In f chk4 \/ f = mario._set_submerged_cam_preset_and_spawn_bubbles \/ f = mario._update_mario_info_for_cam.
Proof.
  intros f H.
  pose proof (proj2 (in_flat_map (fun o => match o with OCall f => [f] | _ => [] end) (obls_ofw (p_suf EP)) f) (ex_intro _ (OCall f) (conj H (or_introl eq_refl)))) as I1.
  clear H.
  rewrite posts_eq in I1.
  unfold chk4. cbn [In] in *.
  destruct I1 as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; auto 8.
Qed.

Lemma anys_in : forall f fty al, In (OAny f fty al) ema_live -> f = mario._play_infinite_stairs_music.
Proof.
  intros f fty al H.
  pose proof (proj2 (in_flat_map (fun o => match o with OAny f _ _ => [f] | _ => [] end) ema_live f) (ex_intro _ (OAny f fty al) (conj H (or_introl eq_refl)))) as I1.
  rewrite ema_live_anys in I1. destruct I1 as [<- | []]. reflexivity.
Qed.

Lemma fb0 : C.fbody mario._set_submerged_cam_preset_and_spawn_bubbles = Some mario.f_set_submerged_cam_preset_and_spawn_bubbles.
Proof. vm_compute. reflexivity. Qed.
Lemma fb1 : C.fbody mario._update_mario_info_for_cam = Some mario.f_update_mario_info_for_cam.
Proof. vm_compute. reflexivity. Qed.
Lemma fb2 : C.fbody mario._play_infinite_stairs_music = Some sound_init.f_play_infinite_stairs_music.
Proof. vm_compute. reflexivity. Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Notation evf := (eval_funcall function_entry2 G).
Notation dry := (FirePf.dry bm).
Notation D8 := (FireSound.dry8 bm).
Definition K1 (m : mem) : Prop := exists i, Mem.load Mint32 m bm 20 = Some (Vint i) /\ i <> FirePf.WSND.
Lemma K1_st : forall m m', (forall ch z, In (ch, z) FireSound.CELLS -> Mem.load ch m' bm z = Mem.load ch m bm z) -> K1 m -> K1 m'.
Proof. intros m m' E (i & L & D). exists i. rewrite (E Mint32 20 ltac:(unfold FireSound.CELLS; cbn [In]; auto 10)). auto. Qed.
Lemma dry_d8 : forall m, dry m -> D8 m /\ K1 m.
Proof. intros m ((p & L & Z0) & Q). split; [ exists (Vint p); split; [ exact L | exists p; split; [ reflexivity | exact Z0 ] ] | exact Q ]. Qed.
Lemma d8_dry : forall m, D8 m -> K1 m -> dry m.
Proof. intros m (w & L & p & -> & Z0) Q. split; [ exists p; split; [ exact L | exact Z0 ] | exact Q ]. Qed.
Lemma ld_dry : forall m m', (forall z, z = 8 \/ z = 20 -> Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) -> dry m -> dry m'.
Proof. intros m m' E ((p & L & Z0) & (i & L1 & N)). split; [ exists p | exists i ]; rewrite E by auto; auto. Qed.
Lemma gms_v : forall v m, MWF m -> gms_val lp v m -> forall b o, v = Vptr b o -> b = bm /\ o = Ptrofs.zero.
Proof using. intros v m HM (gb & Sgb & Lv) b o ->. destruct HM as (_ & _ & _ & _ & _ & R5 & _). exact (R5 gb b o Sgb Lv). Qed.
Lemma Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
Proof using. intros m (_ & _ & _ & _ & _ & R5 & _). exact R5. Qed.

Theorem fl_row : forall fd v m t m' vr, resolves lp mario._mario_handle_special_floors fd -> MWF m -> gms_val lp v m -> evf m fd [v] t m' vr ->
  D8 m -> I.K0 bm m -> D8 m' /\ I.K0 bm m'.
Proof using All.
  intros fd v m t m' vr R HM Gv Ev D0 K0. exact (I.list_dry lp H12 bm bc oc0 SafeB Hsyms Hls Hsq (I.K0 bm) CR (I.K0_st bm) (proj1 cr_ok) (proj1 (proj2 cr_ok)) _ (cr_in _ (or_introl eq_refl)) fd v m t m' vr (gms_v v m HM Gv) Hbm R HM Ev D0 K0).
Qed.

(* ---- update_mario_info_for_cam ---- *)
Ltac ffw_open Hw :=
  let Hf := fresh "Hf" in let Haw := fresh "Haw" in
  pose proof Hw as (_ & _ & _ & _ & Hf & _ & Haw & _);
  pose proof Hf as (Hgn & EX & _);
  ffw_unpack EX;
  pose proof Haw as (ab' & bga & bauc & btab & otab & bt' & ot' & mb' & mo' & B & _);
  pose proof B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & Hbm0).
Lemma cam_dry : forall v m t m' vr, mem_ok_lp bm MWF m -> fworld lp bm m -> gms_val lp v m ->
  evf m (Internal mario.f_update_mario_info_for_cam) [v] t m' vr -> dry m -> dry m'.
Proof using All.
  intros v m t m' vr Hok Hw Hgv Hev.
  pose proof (NaSplit.marg_of_gms lp bm MWF Hgms v m Hok Hgv) as Hmarg.
  ffw_open Hw.
  assert (NB1 : bm <> bbs) by exact (AnimKeep.symne_ids G _ _ _ _ Hbm0 SBS eq_refl).
  assert (NB2 : bm <> bpc) by exact (AnimKeep.symne_ids G _ _ _ _ Hbm0 SP eq_refl).
  assert (Vbs : Plt bbs (Mem.nextblock m)) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ SBS) Hgn).
  assert (Vpc : Plt bpc (Mem.nextblock m)) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ SP) Hgn).
  assert (HQ : Q2 (PH bm bbs bpc) m m').
  { refine (lw_body_frame G (Q2 (PH bm bbs bpc) m) mario.f_update_mario_info_for_cam
              (fun le => le ! mario._m = Some v /\ tp_ok bbs bpc le)
              tp_set_ok bs_store_ok v3_call eq_refl cam_chk
              _ _ _ m [v] t m' vr Hev _ (Q2_refl _ m)).
    - intros id a le m1 v1 Hs Hp HQ1 Ea.
      exact (NaSplit.tp_set lp H12 bm v bbs bpc m id a le m1 v1 Hs Hp HQ1 Hmarg LBS LPC NB1 NB2 Ea).
    - intros lv rhs le m1 t1 le1 m2 out Hs (Hp & Ht) Hx HQ1.
      apply (Q2_trans _ _ _ _ HQ1).
      apply orb_true_iff in Hs as [Hs | Hs].
      + exact (NaSplit.fld_step lp H12 bm v lv rhs le m1 t1 le1 m2 out bbs bpc Hs Hp Hmarg Hx).
      + exact (NaSplit.tp_step lp bm bbs bpc lv rhs le m1 t1 le1 m2 out Hs Ht Hx).
    - intros optid a al le m1 t1 le1 m2 out Hs (Hp & Ht) Hx HQ1.
      assert (Nle : Ple (Mem.nextblock m) (Mem.nextblock m1)) by exact (proj1 (proj2 HQ1)).
      destruct (NaSplit.v3_step lp H12 bm bbs bpc optid a al le m1 t1 le1 m2 out Hs Ht
                  (Plt_Ple_trans _ _ _ Vbs Nle) (Plt_Ple_trans _ _ _ Vpc Nle) Hx) as (HQ2 & ->).
      split; [exact (Q2_trans _ _ _ _ HQ1 HQ2) | exact (conj Hp Ht)].
    - intros le1 Hb1. exact (tp_init v mario.f_update_mario_info_for_cam bbs bpc le1 eq_refl Hb1). }
  apply ld_dry. intros z Hz. apply (Q2_load _ _ _ HQ). cbn [size_chunk]. intros j Hj. unfold PH. split; [ assumption | split; [ assumption | ] ]. lia.
Qed.

Theorem post_row : forall f, In (OCall f) (obls_ofw (p_suf EP)) -> forall fd v m t m' vr, resolves lp f fd ->
  mem_ok_lp bm MWF m -> fworld lp bm m -> gms_val lp v m -> evf m fd [v] t m' vr -> dry m -> dry m'.
Proof using All.
  intros f If fd v m t m' vr R Ok Hw Gv Ev Dr. pose proof Ok as (_ & _ & HM).
  pose proof (posts_in f If) as Q. clear If.
  destruct Q as [Q | [-> | ->]].
  - destruct (dry_d8 m Dr) as (D0 & K0).
    destruct (I.list_dry lp H12 bm bc oc0 SafeB Hsyms Hls Hsq K1 CR K1_st (proj1 cr_ok) (proj1 (proj2 cr_ok)) f (cr_in _ (or_intror Q)) fd v m t m' vr (gms_v v m HM Gv) Hbm R HM Ev D0 K0) as (A & B).
    exact (d8_dry m' A B).
  - pose proof (I.fb_res lp H12 bm bc oc0 SafeB Hsyms Hls Hsq _ _ fb0 fd R) as ->.
    rewrite (NaSplit.ssc_mem lp H12 bm v m t m' vr (NaSplit.marg_of_gms lp bm MWF Hgms v m Ok Gv) (proj1 Hw) Ev). exact Dr.
  - pose proof (I.fb_res lp H12 bm bc oc0 SafeB Hsyms Hls Hsq _ _ fb1 fd R) as ->.
    exact (cam_dry v m t m' vr Ok Hw Gv Ev Dr).
Qed.

Theorem any_row : forall f fty al fd vs m t m' vr, In (OAny f fty al) ema_live -> resolves lp f fd -> fworld lp bm m -> evf m fd vs t m' vr -> dry m -> dry m'.
Proof using All.
  intros f fty al fd vs m t m' vr If R Hw Ev Dr.
  rewrite (anys_in f fty al If) in R. clear If.
  pose proof (I.fb_res lp H12 bm bc oc0 SafeB Hsyms Hls Hsq _ _ fb2 fd R) as ->.
  destruct Hw as (_ & _ & _ & _ & _ & _ & _ & Hl). rewrite (ProRows.pism_mem lp m vs t m' vr Hl Ev). exact Dr.
Qed.

Theorem blk_row : forall st le m t le' m' out, In st ema_blks -> MWF m -> fworld lp bm m -> exec_stmt function_entry2 G empty_env le m st t le' m' out -> dry m -> dry m'.
Proof using All.
  intros st le m t le' m' out Is HM Hw X. rewrite ema_blks_eq in Is. ffw_open Hw. change FFW_OBJ with 136 in Lo.
  destruct Is as [<- | [<- | []]].
  - destruct (blk_flags_eff lp (linked12_LO_mario lp H12) bm MWF Hgms le m t le' m' out HM X) as (mb & mo & vv & _ & _ & _ & Hmo & St & _).
    change MARIOOBJ_OFF with 136 in Hmo. rewrite Hmo in Lo. injection Lo as <- <-.
    apply ld_dry. intros z _. apply (Mem.load_store_other _ _ _ _ _ _ St). left. congruence.
  - destruct (blk_status_eff lp (linked12_LO_mario lp H12) bm MWF Hgms le m t le' m' out HM X) as (mb & mo & _ & _ & _ & Hmo & St & _).
    change MARIOOBJ_OFF with 136 in Hmo. rewrite Hmo in Lo. injection Lo as <- <-.
    apply ld_dry. intros z _. apply (Mem.load_store_other _ _ _ _ _ _ St). left. congruence.
Qed.
End S.
