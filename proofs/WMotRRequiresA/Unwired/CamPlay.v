(* ======================================================================= *)
(* CamPlay.v -- one frame of the camera, on views: what play_cutscene's shot *)
(* (a row of CamPlayTab.play_rows) and tail, then the cutscene that starts,  *)
(* do to the shared cells is the relation CamStep.CAM.                       *)
(*   tl          the tail: (timer, shot) after, from the duration            *)
(*   play_cam    with a cutscene on                                         *)
(*   idle_cam    with none                                                   *)
(*   fr_cell     a global off the walk's footprint keeps its cells           *)
(*   ro_cells    so do the save file and gMarioStates (r_unl, r_ms, r_xz)    *)
(* LEFT for CamStep.Hcam: the runs behind these.                             *)
(*   done: CamEff.body_rel (a body, for any relation on old cells);          *)
(*      CamShot.shot_run, sw_run (one shot, and the switch).                 *)
(*   1. play_cutscene: head (sets, play_flags by es / good_snd), sw_run, then *)
(*      the tail: ts_store and good_snd per store; the only temporaries whose *)
(*      class matters are _c and _t'4 (kept: CamShot.KEEPT).  Values are tl. *)
(*      Compose with body_rel; when no case fits, cutsceneDuration is still  *)
(*      Vundef (body_rel gives the first temporaries) and the tail is stuck.  *)
(*   2. gCamera (CamStep.r_cut reads the cutscene through it): FR lets a pin  *)
(*      cell change, so nothing proved here says a callee keeps it.  Only     *)
(*      update_camera and one unreached body store it by name.  Plan: add its *)
(*      cell to CamHole.HB (one more test in ch_store) and to CamEff.EF2.     *)
(*   3. update_camera: init_camera's `if' by hand (cam_ini: the bit is on    *)
(*      only with no cutscene), the rest by CamKnow.kw; then get_val,        *)
(*      start_fun, and play_cam or idle_cam.                                 *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Clight.
From SM64.Generated Require camera level_update save_file.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable CamFootInst.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamHole CamEffTab CamEff CamStatTab CamPlayTab LidHold HoldFrame HoldSame HoldBody HoldSteps CamStep.
From SM64.Proofs.WMotRRequiresA Require AudioInv.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Definition short (z : Z) : Z := Int.signed (Int.sign_ext 16 (Int.repr z)).
Definition tl (d T s : Z) : Z * Z :=
  if negb (d =? 0) && (0 <=? T) then let t := if T <? 16383 then T + 1 else T in if t =? d then (0, short (s + 1)) else (t, s) else (0, 0).
Lemma tl_stop : forall d x T s, stops d x = true -> e_cut x = true -> tl d (match e_tim x with Some t => t | None => T end) s = (0, 0).
Proof.
  intros d x T s H C. unfold stops in H. rewrite C in H. cbn [negb orb] in H. unfold tl. destruct (d =? 0); [ reflexivity | ]. cbn [orb negb andb] in *.
  destruct (e_tim x); [ | discriminate H ]. apply Z.eqb_eq in H. subst. reflexivity.
Qed.
(* a cutscene that starts: the object's, or one of get_cutscene_from_mario_status's *)
Lemma cl_no : forall n, existsb (Z.eqb n) CLIST = true -> isin n STOPC = false /\ n <> PREP /\ n <> READ /\ 0 <= n.
Proof.
  intros n H. apply existsb_exists in H as (z & I & E). apply Z.eqb_eq in E. subst z.
  assert (A : forallb (fun n => negb (isin n STOPC) && negb (n =? PREP) && negb (n =? READ) && (0 <=? n)) CLIST = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) A n I) as Q. cbv beta in Q. repeat (apply andb_prop in Q as [Q ?]).
  repeat match goal with K : negb _ = true |- _ => apply negb_true_iff in K end.
  repeat match goal with K : (_ =? _) = false |- _ => apply Z.eqb_neq in K | K : (_ <=? _) = true |- _ => apply Z.leb_le in K end. auto.
Qed.
Lemma rows_pos : forallb (fun r => 0 <=? pr_k r) play_rows = true.
Proof. vm_compute. reflexivity. Qed.
Section FRAME.
Variables v w : view.
Hypothesis Hw : w = cmk v (v_time w) (v_cut w) (v_ctm w) (v_shot w) (v_obj w) (v_rec w).
Hypothesis Hv : holdv v = true.
Hypothesis Ha : Z.testbit (v_time w) T_ACT = Z.testbit (v_time v) T_ACT.
Hypothesis Ho : v_obj w = v_obj v \/ v_obj w = 0.
Variable n : Z.
Hypothesis Hn : 0 <= n /\ (n = v_obj v \/ existsb (Z.eqb n) CLIST = true).
Notation REQ u := (Z.testbit (v_time u) T_REQ).

Lemma hv3 : (v_cut v = 0 -> v_ctm v = 0 /\ v_shot v = 0) /\ msgt v = true /\ (REQ v = true -> isin (v_act v) STOPA = true \/ isin (v_cut v) STOPC = true /\ msg0 v = true).
Proof.
  pose proof Hv as H. unfold holdv in H. repeat (apply andb_prop in H as [H ?]). split; [ | split; [ assumption | ] ].
  - intros E. rewrite E in H. cbn [Z.eqb implb] in H. apply andb_prop in H as [A B]. apply Z.eqb_eq in A, B. auto.
  - intros E. match goal with K : implb (REQ v) _ = true |- _ => rewrite E in K; cbn [implb] in K; apply orb_prop in K as [K | K]; [ auto | apply andb_prop in K; auto ] end.
Qed.
Lemma n_src : isin n STOPC = true -> isin (v_obj v) STOPC = true.
Proof. intros H. destruct Hn as (_ & [<- | C]); [ exact H | rewrite (proj1 (cl_no _ C)) in H; discriminate H ]. Qed.
Lemma o_src : isin (v_obj w) STOPC = true -> isin (v_obj v) STOPC = true.
Proof. intros H. destruct Ho as [E | E]; rewrite E in H; [ exact H | discriminate H ]. Qed.
Lemma m0 : forall u, v_ctm u = 0 -> v_shot u = 0 -> msgt u = true /\ msg0 u = true.
Proof. intros u A B. unfold msgt, msg0. rewrite A, B. cbn. destruct (v_cut u =? READ); auto. Qed.

(* no cutscene on *)
Theorem idle_cam : v_cut v = 0 -> v_cut w = n -> v_ctm w = v_ctm v -> v_shot w = v_shot v -> REQ w = REQ v -> v_rec w = v_rec v \/ v_rec w = 0 -> CAM v w.
Proof.
  intros C0 Cw Tw Sw Rq Rc. destruct hv3 as (I0 & _ & RQ). destruct (I0 C0) as (T0 & S0). destruct (m0 w ltac:(congruence) ltac:(congruence)) as (M1 & M2).
  constructor; try assumption.
  - intros _. split; congruence.
  - auto.
  - intros E. rewrite C0 in E. discriminate E.
  - intros E. destruct Rc as [R | R]; [ left; congruence | rewrite R in E; discriminate E ].
  - split; [ rewrite Cw; intros H; right; exact (n_src H) | exact o_src ].
  - rewrite Cw. apply Hn.
  - rewrite Rq. intros H. right. split; [ exact H | left; rewrite C0; reflexivity ].
  - auto.
Qed.

(* a cutscene on: a shot, the tail, and the next cutscene *)
Theorem play_cam : forall r x, In r play_rows -> In x (pr_l r) -> v_cut v = pr_k r -> v_cut v <> 0 -> v_shot v = pr_s r ->
  (v_ctm w, v_shot w) = tl (pr_d r) (match e_tim x with Some t => t | None => v_ctm v end) (v_shot v) ->
  v_cut w = (if e_cut x then n else v_cut v) -> v_rec w = (if e_cut x then v_cut v else v_rec v) ->
  REQ w = (match e_ts x with Some b => b | None => REQ v end) -> CAM v w.
Proof.
  intros r x Ir Ix Ck C0 Sk Tw Cw Rw Rq. pose proof (proj1 (forallb_forall _ _) rows_ok r Ir) as Q. cbv beta in Q. apply andb_prop in Q as (_ & Q).
  pose proof (proj1 (forallb_forall _ _) Q x Ix) as X. pose proof (proj1 (forallb_forall _ _) rows_pos r Ir) as Kp. cbv beta in Kp. apply Z.leb_le in Kp. clear Q Ir Ix. unfold x_ok in X. rewrite <- Ck, <- Sk in X. rewrite <- Ck in Kp. clear Ck Sk. set (d := pr_d r) in *. clearbody d. clear r.
  apply andb_prop in X as (X & X8). apply andb_prop in X as (X & X7). apply andb_prop in X as (X & X6). apply andb_prop in X as (X & X5).
  apply andb_prop in X as (X & X4). apply andb_prop in X as (X & _). apply andb_prop in X as (X1 & _).
  destruct hv3 as (_ & Mt & RQ).
  assert (St : e_cut x = true -> v_ctm w = 0 /\ v_shot w = 0) by (intros E; rewrite (tl_stop _ _ _ _ X1 E) in Tw; injection Tw; auto).
  (* READ_MESSAGE's first shot *)
  assert (RD : v_cut v = READ -> v_shot v = 0 -> e_cut x = false /\ 0 <= v_ctm v <= 16383 /\
     (v_ctm w = 0 /\ (v_shot w = 0 \/ REQ w = false) \/ v_shot w = 0 /\ 0 <= v_ctm w <= 16383)).
  { intros E S. rewrite E, S in X8. change (READ =? 171) with true in X8. cbn [negb orb Z.eqb] in X8. apply andb_prop in X8 as (X8 & X9). apply andb_prop in X8 as (Xd & Xc).
    apply Z.eqb_eq in Xd. apply negb_true_iff in Xc. unfold msgt in Mt. rewrite E, S, Z.eqb_refl in Mt. cbn [andb Z.eqb implb] in Mt. apply andb_prop in Mt as (A & B). apply Z.leb_le in A, B.
    split; [ exact Xc | split; [ lia | ] ]. rewrite Xd, S in Tw. destruct (e_tim x) as [t|].
    - apply andb_prop in X9 as (X9 & Xt). apply Z.eqb_eq in X9. subst t. change (tl 32767 32767 0) with (0, short 1) in Tw. injection Tw as T1 S1.
      left. split; [ exact T1 | right ]. rewrite Rq. unfold ts_is in Xt. destruct (e_ts x) as [[]|]; [ discriminate Xt | reflexivity | discriminate Xt ].
    - unfold tl in Tw. rewrite (proj2 (Z.leb_le _ _) A) in Tw. cbn [negb andb Z.eqb] in Tw. right.
      destruct (Z.ltb_spec (v_ctm v) 16383); (destruct (Z.eqb_spec (if true then v_ctm v + 1 else 0) 32767) as [? | _]; [ cbn in *; lia | ]).
      + destruct (Z.eqb_spec (v_ctm v + 1) 32767); [ lia | ]. injection Tw as -> ->. lia.
      + destruct (Z.eqb_spec (v_ctm v) 32767); [ lia | ]. injection Tw as -> ->. lia. }
  (* the shot number is 0 after only with the clock at 0, or unchanged *)
  assert (Sz : v_shot w = 0 -> v_ctm w = 0 \/ v_shot v = 0).
  { unfold tl in Tw. intros S0. destruct (negb (d =? 0) && _); [ | injection Tw; auto ]. cbv zeta in Tw. destruct (_ =? d); injection Tw as T1 S1; [ auto | right; congruence ]. }
  assert (MT : msgt w = true).
  { unfold msgt. destruct (Z.eqb_spec (v_shot w) 0) as [S0 | ]; [ | rewrite andb_false_r; reflexivity ]. destruct (Z.eqb_spec (v_cut w) READ) as [E | ]; [ cbn [andb implb] | reflexivity ].
    destruct (Sz S0) as [-> | S1]; [ reflexivity | ]. destruct (e_cut x) eqn:Ec; [ destruct (St eq_refl) as (-> & _); reflexivity | ]. rewrite Cw in E.
    destruct (RD E S1) as (_ & _ & [(-> & _) | (_ & B)]); [ reflexivity | ]. apply andb_true_intro; split; apply Z.leb_le; lia. }
  assert (SR : v_cut v = READ -> v_shot v <> 0 -> e_ts x = None).
  { intros E S. rewrite E in X8. change (READ =? 171) with true in X8. rewrite (proj2 (Z.eqb_neq _ _) S) in X8. cbn [negb orb] in X8. unfold no_ts in X8. destruct (e_ts x); [ discriminate X8 | reflexivity ]. }
  assert (RV : v_cut v = READ -> v_shot v <> 0 -> REQ v = true -> isin (v_act v) STOPA = true).
  { intros E S T. destruct (RQ T) as [K | (_ & K)]; [ exact K | ]. unfold msg0 in K. rewrite E, Z.eqb_refl, (proj2 (Z.eqb_neq _ _) S) in K. discriminate K. }
  constructor; try assumption.
  - intros N. rewrite Cw in N. destruct (e_cut x); [ auto | contradiction ].
  - intros E. contradiction.
  - intros E S B. rewrite E, S in X7. change (PREP =? 150) with true in X7. cbn [negb orb andb Z.eqb] in X7. apply andb_prop in X7 as (Xi & Xd). apply Z.eqb_eq in Xd.
    destruct (eff_eq x e_id) as [-> | ]; [ | discriminate Xi ]. cbn [e_cut e_tim e_id] in Cw, Tw. rewrite Xd, S in Tw. unfold tl in Tw. rewrite (proj2 (Z.leb_le _ _) (proj1 B)) in Tw. cbn [negb andb Z.eqb] in Tw.
    rewrite (proj2 (Z.ltb_lt (v_ctm v) 16383)) in Tw by lia. rewrite (proj2 (Z.eqb_neq (v_ctm v + 1) 170)) in Tw by lia. injection Tw as -> ->. rewrite Cw. auto.
  - rewrite Rw. destruct (e_cut x); auto.
  - split; [ | exact o_src ]. rewrite Cw. destruct (e_cut x); [ intros H; right; exact (n_src H) | auto ].
  - rewrite Cw. destruct (e_cut x); [ apply Hn | exact Kp ].
  - intros T. change (existsb (Z.eqb (v_cut v)) [162; 163; 171]) with (isin (v_cut v) STOPC) in X5. destruct (isin (v_cut v) STOPC) eqn:I0.
    + destruct (e_cut x) eqn:Ec; [ right | left; rewrite Cw; exact I0 ]. cbn [negb orb] in X6.
      assert (E : ts_is x false = true \/ v_cut v = READ).
      { unfold isin, STOPC in I0. cbn [existsb] in I0, X6. unfold READ. destruct (v_cut v =? 162); [ auto | ]. destruct (v_cut v =? 163); [ auto | ]. destruct (Z.eqb_spec (v_cut v) 171); [ auto | discriminate I0 ]. }
      destruct E as [E | E]; [ exfalso; unfold ts_is in E; rewrite Rq in T; destruct (e_ts x) as [[]|]; discriminate | ].
      assert (S : v_shot v <> 0) by (intros S; destruct (RD E S) as (K & _); discriminate K).
      rewrite (SR E S) in Rq. rewrite Rq in T. split; [ exact T | right; exact (RV E S T) ].
    + right. split; [ | auto ]. rewrite orb_false_r in X5. unfold ts_is in X5. rewrite Rq in T. destruct (e_ts x) as [[]|]; [ discriminate X5 | discriminate T | exact T ].
  - intros T. destruct (Z.eqb_spec (v_cut w) READ) as [E | N]; [ | right; unfold msg0; rewrite (proj2 (Z.eqb_neq _ _) N); reflexivity ].
    destruct (e_cut x) eqn:Ec; [ right; destruct (St eq_refl) as (A & B); exact (proj2 (m0 w A B)) | ]. rewrite Cw in E.
    destruct (Z.eq_dec (v_shot v) 0) as [S | S].
    + destruct (RD E S) as (_ & _ & [(A & [B | B]) | (A & B)]); [ right; exact (proj2 (m0 w A B)) | congruence | right ].
      unfold msg0. rewrite A, (proj2 (Z.leb_le _ _) (proj1 B)), (proj2 (Z.leb_le _ _) (proj2 B)). destruct (v_cut w =? READ); reflexivity.
    + left. rewrite (SR E S) in Rq. rewrite Rq in T. exact (RV E S T).
Qed.
End FRAME.

(* ---- the cells the camera never writes ---- *)
Section CELLS.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Variables (cb : block) (co : Z) (nl : block).
  Hypothesis Hgcb : forall g b, Genv.find_symbol ge g = Some b -> b <> cb.
  Hypothesis HG : forall g b, Genv.find_symbol ge g = Some b -> Plt b nl.
  Definition off_fp (x : ident) : bool := negb (mem_idf x ch_FP) && negb (mem_idf x XP2) && negb (mem_idf x (map fst ch_pins)).
  Lemma off3 : forall x, off_fp x = true -> mem_idf x ch_FP = false /\ mem_idf x XP2 = false /\ mem_idf x (map fst ch_pins) = false.
  Proof. intros x. unfold off_fp. destruct (mem_idf x ch_FP), (mem_idf x XP2), (mem_idf x (map fst ch_pins)); intros E; try discriminate E; auto. Qed.
  Lemma fr_cell : forall x b m m', off_fp x = true -> Genv.find_symbol ge x = Some b -> Ple nl (Mem.nextblock m) ->
    FR ge ch_FP ch_pins cb co cf_SZ nl XP2 m m' -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
  Proof.
    intros x b m m' E S Hnl (_ & U) ch z. destruct (off3 x E) as (E1 & E2 & E3). clear E.
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (Plt_Ple_trans _ _ _ (HG _ _ S) Hnl) | ]. intros i _. split; [ | split ].
    - intros [(g & Hg & Hsg) | [Hl | (Eb & _)]].
      + rewrite (Genv.genv_vars_inj ge _ _ Hsg S) in Hg. rewrite Hg in E1. discriminate E1.
      + exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ S) Hl)).
      + exact (Hgcb _ _ S Eb).
    - intros (y & c & Hp & Hsx & _). rewrite (Genv.genv_vars_inj ge _ _ Hsx S) in Hp. rewrite (In_mem_idf _ _ (pin_of_in _ _ _ Hp)) in E3. discriminate E3.
    - intros (g & Hg & Hsg). rewrite (Genv.genv_vars_inj ge _ _ Hsg S) in Hg. rewrite Hg in E2. discriminate E2.
  Qed.
  Definition ro_ids : list ident := [MS; save_file._gSaveBuffer; save_file._gCurrSaveFileNum; save_file._gCurrCourseNum].
  Lemma ro_off : forallb off_fp ro_ids = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma ro_gl : forall m m', Ple nl (Mem.nextblock m) -> FR ge ch_FP ch_pins cb co cf_SZ nl XP2 m m' -> forall x, In x ro_ids -> forall ch z, gl ge m' ch x z = gl ge m ch x z.
  Proof.
    intros m m' N F x I ch z. unfold gl. destruct (Genv.find_symbol ge x) as [b|] eqn:S; [ | reflexivity ]. rewrite !CM.load_eq.
    exact (fr_cell x b m m' (proj1 (forallb_forall _ _) ro_off x I) S N F ch z).
  Qed.
  (* CamStep.camr's r_unl, r_ms, r_xz *)
  Theorem ro_cells : forall m m', Ple nl (Mem.nextblock m) -> FR ge ch_FP ch_pins cb co cf_SZ nl XP2 m m' ->
    rd_unl ge m' = rd_unl ge m /\ (forall ch z, z = M_ACT \/ z = M_ST -> gl ge m' ch MS z = gl ge m ch MS z)
    /\ (forall z, z = M_PX \/ z = M_PZ -> gl ge m' Mfloat32 MS z = gl ge m Mfloat32 MS z).
  Proof.
    intros m m' N F. pose proof (ro_gl m m' N F) as K. assert (I : In MS ro_ids) by (left; reflexivity). split; [ | split; intros; apply (K MS I) ].
    unfold rd_unl. rewrite !(K save_file._gCurrSaveFileNum), !(K save_file._gCurrCourseNum) by (unfold ro_ids; cbn [In]; tauto).
    destruct (zs (gl ge m Mint16signed save_file._gCurrSaveFileNum 0)); [ | reflexivity ]. destruct (zs (gl ge m Mint16signed save_file._gCurrCourseNum 0)); [ | reflexivity ].
    rewrite (K save_file._gSaveBuffer) by (unfold ro_ids; cbn [In]; tauto). reflexivity.
  Qed.
End CELLS.
