(* ======================================================================= *)
(* CamUpd.v -- update_camera, run whole, along CamUpdTab's cut.             *)
(*   gc_run     gCamera = c stores the pointer the cell already holds: no   *)
(*              byte changes (cam_pins with SavePin.cut_no: CamUpdEnd)       *)
(*   ini_run    init_camera runs only with no cutscene on; after it the     *)
(*              flags' bit 11 is off                                        *)
(*   upd_run    the shared cells after update_camera: with a cutscene on,    *)
(*              one row of play_cutscene, and the next cutscene if it ended; *)
(*              with none, the cutscene that starts (UPD)                    *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Memdata
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require camera.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamHole CamEffTab CamEff CamKnowTab CamKnow CamLeft CamStatTab CamStat CamPlayTab CamPlay CamShot CamCut CamUpdTab.
From SM64.Proofs Require FpuFloor MtxfBody MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require AudioInv TabDef Tabs.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

(* ---- 1. a store of the pointer a cell already holds changes no byte ---- *)
Lemma dec_ptr : forall a b c d b0 o0, decode_val Mint32 [a; b; c; d] = Vptr b0 o0 -> [a; b; c; d] = encode_val Mint32 (Vptr b0 o0).
Proof.
  intros a b c d b0 o0 H. unfold decode_val in H. destruct (proj_bytes [a; b; c; d]); [ discriminate H | ]. change Archi.ptr64 with false in H. cbv iota in H.
  assert (P : proj_value Q32 [a; b; c; d] = Vptr b0 o0) by (destruct (proj_value Q32 [a; b; c; d]); unfold Val.load_result in H; try change Archi.ptr64 with false in H; first [ exact H | discriminate H ]). clear H.
  unfold proj_value in P. destruct a as [| | v q n]; try discriminate P.
  destruct (check_value (size_quantity_nat Q32) v Q32 (Fragment v q n :: [b; c; d])) eqn:C; [ | discriminate P ]. subst v.
  change (size_quantity_nat Q32) with 4%nat in C. cbn [check_value] in C.
  repeat match type of C with context [ match ?x with Undef => _ | Byte _ => _ | Fragment _ _ _ => _ end ] => destruct x; cbn [check_value] in C; try (rewrite ?andb_false_r in C; discriminate C) end.
  repeat (apply andb_prop in C as (C & ?)).
  repeat match goal with K : proj_sumbool _ = true |- _ => apply proj_sumbool_true in K | K : (_ && _)%bool = true |- _ => apply andb_prop in K as (K & ?) | K : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in K end.
  subst. reflexivity.
Qed.
Lemma store_same : forall m b b0 o0 m', Mem.load Mint32 m b 0 = Some (Vptr b0 o0) -> Mem.store Mint32 m b 0 (Vptr b0 o0) = Some m' -> Mem.unchanged_on (fun _ _ => True) m m'.
Proof.
  intros m b b0 o0 m' L S. apply Mem.load_result in L. change (size_chunk_nat Mint32) with 4%nat in L. cbn [Mem.getN] in L. symmetry in L. apply dec_ptr in L.
  constructor.
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ S). apply Ple_refl.
  - intros b1 z k p _ _. split; [ apply (Mem.perm_store_1 _ _ _ _ _ _ S) | apply (Mem.perm_store_2 _ _ _ _ _ _ S) ].
  - intros b1 z _ _. rewrite (Mem.store_mem_contents _ _ _ _ _ _ S). rewrite PMap.gsspec. destruct (peq b1 b) as [-> | _]; [ | reflexivity ].
    rewrite <- L. cbn [Mem.setN]. rewrite !ZMap.gsspec.
    repeat match goal with |- context [ if ZIndexed.eq ?x ?y then _ else _ ] => destruct (ZIndexed.eq x y) as [-> | ]; [ reflexivity | ] end. reflexivity.
Qed.

(* ---- 2. integers ---- *)
Lemma and_b11 : forall f, Int.eq (Int.and f (Int.repr 2048)) Int.zero = negb (Int.testbit f 11).
Proof.
  intros f. assert (P : forall i, 0 <= i < Int.zwordsize -> Int.testbit (Int.repr 2048) i = (11 =? i)).
  { intros i Hi. rewrite Int.testbit_repr by exact Hi. change 2048 with (2 ^ 11). apply Z.pow2_bits_eqb. lia. }
  assert (W : 0 <= 11 < Int.zwordsize) by (change Int.zwordsize with 32; lia).
  pose proof (Int.eq_spec (Int.and f (Int.repr 2048)) Int.zero) as E. destruct (Int.testbit f 11) eqn:B; cbn [negb].
  - destruct (Int.eq _ _); [ exfalso | reflexivity ]. apply (f_equal (fun x => Int.testbit x 11)) in E.
    rewrite Int.bits_and, B, P, Int.bits_zero in E by exact W. discriminate E.
  - replace (Int.and f (Int.repr 2048)) with Int.zero; [ apply Int.eq_true | ]. symmetry. apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_and, Int.bits_zero by exact Hi. rewrite P by exact Hi. destruct (Z.eqb_spec 11 i) as [<- | _]; [ rewrite B; reflexivity | apply andb_false_r ].
Qed.
Lemma clr_b11 : forall f, Int.testbit (Int.sign_ext 16 (Int.and f (Int.not (Int.repr 2048)))) 11 = false.
Proof.
  intros f. assert (W : 0 <= 11 < Int.zwordsize) by (change Int.zwordsize with 32; lia). rewrite bit11, Int.bits_and by exact W. rewrite Int.bits_not by exact W.
  rewrite Int.testbit_repr by exact W. change (Z.testbit 2048 11) with true. apply andb_false_r.
Qed.

(* ---- 3. statements that end normally ---- *)
Lemma nrm_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
  (nrm s = true -> out = Out_normal) /\ (brk s = true -> out = Out_normal \/ out = Out_break).
Proof.
  intros ge e le m s t le' m' out X. induction X; cbn [nrm brk]; try (split; intros Q; first [ discriminate Q | auto ]; fail).
  - split; intros Q; apply andb_prop in Q as (Q1 & Q2); [ apply IHX2 | apply IHX2 ]; assumption.
  - split; intros Q; apply andb_prop in Q as (Q1 & Q2); [ exact (proj1 IHX Q1) | exact (proj2 IHX Q1) ].
  - split; intros Q; apply andb_prop in Q as (Q1 & Q2); destruct b; [ exact (proj1 IHX Q1) | exact (proj1 IHX Q2) | exact (proj2 IHX Q1) | exact (proj2 IHX Q2) ].
  - assert (K : brk_ls sl = true -> outcome_switch out = Out_normal).
    { intros Q. destruct (proj2 IHX (ls_seq brk brk_ls (fun _ _ => eq_refl) eq_refl (fun _ _ _ => eq_refl) n sl Q)) as [-> | ->]; reflexivity. }
    split; intros Q; [ exact (K Q) | left; exact (K Q) ].
Qed.

Section UPD.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
  Variables (cb : block) (co : Z).
  Hypothesis HSZ : 0 <= co /\ co + cf_SZ <= Ptrofs.max_unsigned.
  Hypothesis Hgcb : forall g b, Genv.find_symbol ge g = Some b -> b <> cb.
  Variable nl : block.
  Hypothesis HG : forall g b, Genv.find_symbol ge g = Some b -> Plt b nl.
  Hypothesis Hcbnl : Plt cb nl.
  Notation AI := (AudioInv.AudioInv ge).
  Notation vokm := (vokm ge ch_FP cb co cf_SZ nl).
  Notation St := (St ge ch_FP ch_pins cb co cf_SZ nl AI).
  Notation FR := (FR ge ch_FP ch_pins cb co cf_SZ nl).
  Notation KTP := (KTP ge ch_FP cb co cf_SZ nl).
  Notation KEIL := (KEIL nl).
  Notation FK := (FK ge).
  Notation cp := (Vptr cb (Ptrofs.repr co)).
  Notation X := (exec_stmt function_entry2 ge).
  Notation TABS := (TabDef.TABS ge).
  Notation KF := (KF lp).
  Notation ld := (ld lp).
  Notation rdc m := (Mem.load Mint8unsigned m cb (co + 48)).
  Notation cce := (CamLeft.cam_ce lp H12).
  Notation GG := (GG lp cb co nl).
  Notation CL := (CL lp cb co).
  Notation EF := (EF lp cb co).

  Lemma same_gg : forall m m', Mem.unchanged_on (fun _ _ => True) m m' -> PK m m' -> St m -> GG m m'.
  Proof.
    intros m m' U P S. assert (Nb : Ple (Mem.nextblock m) (Mem.nextblock m')) by exact (Mem.unchanged_on_nextblock _ _ _ U).
    split; [ split; [ exact P | eapply Mem.unchanged_on_implies; [ exact U | intros; exact I ] ] | split; [ exact (fk_unch ge _ _ _ U (fun _ _ _ _ => I)) | ] ].
    destruct S as ((Pv & Ai) & N). split; [ split | exact (Ple_trans _ _ _ N Nb) ].
    - intros x c b Hp Hs v L. rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ U) in L; [ | exact (Plt_Ple_trans _ _ _ (HG _ _ Hs) N) | intros; exact I ].
      exact (fvok_mono _ _ _ _ _ _ _ _ _ _ Nb (Pv x c b Hp Hs v L)).
    - refine (ch_HInv lp cb co Hgcb nl HG cf_SZ ch_pins (or_intror eq_refl) m m' N _ Ai). eapply Mem.unchanged_on_implies; [ exact U | intros; exact I ].
  Qed.
  Lemma st_old : forall m m' ch b z, Mem.unchanged_on (fun _ _ => True) m m' -> St m -> Plt b nl -> Mem.load ch m' b z = Mem.load ch m b z.
  Proof. intros m m' ch b z U (_ & N) L. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (Plt_Ple_trans _ _ _ L N) | intros; exact I ]. Qed.

  (* the two cells read by hand *)
  Definition gcam (m : mem) : Prop := exists b, Genv.find_symbol ge GCID = Some b /\ Mem.load Mint32 m b 0 = Some cp.
  Definition flg (m : mem) (f : int) : Prop := exists b, Genv.find_symbol ge FLGID = Some b /\ Mem.load Mint16signed m b 0 = Some (Vint f).
  Lemma flg_off : forall m m' f, FK m m' -> flg m f -> Int.testbit f 11 = false -> exists f', flg m' f' /\ Int.testbit f' 11 = false.
  Proof.
    intros m m' f (K & _) (b & S & L) B. destruct (K b f S L) as (f' & L' & Q). exists f'. split; [ exists b; auto | ].
    destruct (Int.testbit f' 11); [ rewrite (Q eq_refl) in B; discriminate B | reflexivity ].
  Qed.
  Lemma flg_any : forall m m' f, FK m m' -> flg m f -> exists f', flg m' f' /\ (Int.testbit f' 11 = true -> Int.testbit f 11 = true).
  Proof. intros m m' f (K & _) (b & S & L). destruct (K b f S L) as (f' & L' & Q). exists f'. split; [ exists b; auto | exact Q ]. Qed.
  Lemma gcam_gk : forall m m', GG m m' -> gcam m -> gcam m'.
  Proof. intros m m' (_ & (_ & K) & _) (b & S & L). exists b. split; [ exact S | exact (Mem.load_unchanged_on _ _ _ _ _ _ _ K (fun _ _ => S) L) ]. Qed.

  Lemma sqr : forall e le m a b t le' m' out, X e le m (Ssequence a b) t le' m' out -> nrm a = true ->
    exists t1 le1 m1 t2, X e le m a t1 le1 m1 Out_normal /\ X e le1 m1 b t2 le' m' out.
  Proof. intros e le m a b t le' m' out H N. apply sq_i in H as [H | (H & Q)]; [ exact H | destruct (Q (proj1 (nrm_ok _ _ _ _ _ _ _ _ _ H) N)) ]. Qed.
  (* what an effect that only zeroes the object's or the recent cutscene does *)
  Lemma CL_zo : forall o r x m m' cu tm sh ob rc ts, EF x m m' -> zo o r x = true -> CL m cu tm sh ob rc ts ->
    exists ob' rc', CL m' cu tm sh ob' rc' ts /\ (ob' = ob \/ o = true /\ ob' = Int.zero) /\ (rc' = rc \/ r = true /\ rc' = Int.zero).
  Proof.
    intros o r [c t s o1 r1] m m' cu tm sh ob rc ts (E1 & E2 & E3 & E4 & E5 & E6) Z (C1 & C2 & C3 & C4 & C5 & C6). unfold zo in Z. cbn [e_cut e_tim e_ts e_obj e_rec] in *.
    destruct c; [ discriminate Z | ]. destruct t; [ discriminate Z | ]. destruct s; [ discriminate Z | ]. cbn [negb andb] in Z. apply andb_prop in Z as (Zo & Zr).
    exists (if o1 then Int.zero else ob), (if r1 then Int.zero else rc). split; [ | split; [ destruct o1; [ right; destruct o; [ auto | discriminate Zo ] | auto ] | destruct r1; [ right; destruct r; [ auto | discriminate Zr ] | auto ] ] ].
    split; [ congruence | ]. split; [ rewrite (gk_ld _ _ _ _ _ E2); exact C2 | ]. split; [ rewrite (gk_ld _ _ _ _ _ E6); exact C3 | ].
    split; [ | split; [ | rewrite (gk_ld _ _ _ _ _ E3); exact C6 ] ].
    - destruct o1; cbn [zk] in E4; [ destruct (ld_i _ _ _ _ _ C4) as (b & S & _); rewrite (ld_s _ _ _ _ _ S); exact (E4 b S) | rewrite (gk_ld _ _ _ _ _ E4); exact C4 ].
    - destruct r1; cbn [zk] in E5; [ destruct (ld_i _ _ _ _ _ C5) as (b & S & _); rewrite (ld_s _ _ _ _ _ S); exact (E5 b S) | rewrite (gk_ld _ _ _ _ _ E5); exact C5 ].
  Qed.

  Section RUN.
  Variable e : env.
  Hypothesis Ee : forall x, x <> camera._filler -> e ! x = None.
  Definition I0 (le : temp_env) (m : mem) : Prop := KEIL m ulv e /\ KTP m utc le /\ St m /\ le ! camera._c = Some cp.
  Lemma I0_gg : forall le m m', GG m m' -> I0 le m -> I0 le m'.
  Proof.
    intros le m m' G (K & P & _ & L). pose proof (GG_n _ _ _ _ _ _ G) as N. destruct G as (_ & _ & S).
    exact (conj (KEIL_mono nl _ _ _ _ N K) (conj (KTP_mono ge ch_FP cb co cf_SZ nl _ _ _ _ N P) (conj S L))).
  Qed.
  Lemma gstep : forall s le m t le' m' out, ugood s = true -> X e le m s t le' m' out -> I0 le m -> out = Out_normal /\ GG m m' /\ EF e_id m m' /\ I0 le' m'.
  Proof.
    intros s le m t le' m' out G H (K & P & S & L). unfold ugood in G. apply andb_prop in G as (G & Gn). apply andb_prop in G as (G & Gm).
    destruct (good_snd lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl _ ulv utc fN cce s G _ _ _ _ _ _ _ H K P S) as (F1 & S1 & P1 & _ & Fk & Ei).
    pose proof (conj F1 (conj Fk S1) : GG m m') as Gg. split; [ exact (proj1 (nrm_ok _ _ _ _ _ _ _ _ _ H) Gm) | split; [ exact Gg | split; [ exact Ei | ] ] ].
    split; [ exact (KEIL_mono nl _ _ _ _ (GG_n _ _ _ _ _ _ Gg) K) | split; [ exact P1 | split; [ exact S1 | ] ] ]. rewrite <- L. exact (asgd_ok _ _ _ _ _ _ _ _ _ _ H Gn).
  Qed.
  Lemma usq : forall l z le m t le' m' out, forallb ugood l = true -> X e le m (sq l z) t le' m' out -> I0 le m ->
    exists le1 m1 t1, GG m m1 /\ EF e_id m m1 /\ I0 le1 m1 /\ X e le1 m1 z t1 le' m' out.
  Proof.
    induction l as [| a l IH]; intros z le m t le' m' out G H J; cbn [sq] in H.
    - exists le, m, t. split; [ exact (GG_rf _ _ _ _ _ (proj1 (proj2 (proj2 J)))) | split; [ apply EF_refl | auto ] ].
    - cbn [forallb] in G. apply andb_prop in G as (Ga & G). pose proof Ga as Gm. unfold ugood in Gm. apply andb_prop in Gm as (Gm & _). apply andb_prop in Gm as (_ & Gm).
      apply sqr in H as (? & le1 & m1 & ? & H1 & H2); [ | exact Gm ]. destruct (gstep _ _ _ _ _ _ _ Ga H1 J) as (_ & G1 & E1 & J1).
      destruct (IH _ _ _ _ _ _ _ G H2 J1) as (le2 & m2 & t2 & G2 & E2 & J2 & H3). exists le2, m2, t2.
      split; [ exact (GG_tr _ _ _ _ _ _ _ G1 G2) | split; [ exact (EF_seq _ _ _ _ _ _ _ _ E1 E2) | auto ] ].
  Qed.
  Lemma zstep : forall o r s le m t le' m' out, es_zo o r s = true -> nrm s = true -> negb (mem_idf camera._c (asgd s)) = true -> X e le m s t le' m' out -> I0 le m ->
    out = Out_normal /\ GG m m' /\ I0 le' m' /\ exists x, zo o r x = true /\ EF x m m'.
  Proof.
    intros o r s le m t le' m' out Z Gm Gn H (K & P & S & L). unfold es_zo in Z. destruct (es (prog_comp_env camera.prog) ulv utc fN ef_tab s) as [y|] eqn:E; [ | discriminate Z ].
    pose proof (proj1 (nrm_ok _ _ _ _ _ _ _ _ _ H) Gm) as ->.
    destruct (proj1 (es_sound lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl _ ulv utc fN ef_tab cce (ef_sound lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl)) s y E _ _ _ _ _ _ _ H K P S)
      as (F1 & S1 & P1 & _ & Fk & (x & Ix & Ex)).
    pose proof (conj F1 (conj Fk S1) : GG m m') as Gg. split; [ reflexivity | split; [ exact Gg | split ] ].
    - split; [ exact (KEIL_mono nl _ _ _ _ (GG_n _ _ _ _ _ _ Gg) K) | split; [ exact P1 | split; [ exact S1 | ] ] ]. rewrite <- L. exact (asgd_ok _ _ _ _ _ _ _ _ _ _ H Gn).
    - exists x. exact (conj (proj1 (forallb_forall _ _) Z x Ix) Ex).
  Qed.
  (* g(c) *)
  Lemma callc_i : forall r g le m t le' m' out, X e le m (callc r g) t le' m' out -> g <> camera._filler -> le ! camera._c = Some cp ->
    le' = le /\ out = Out_normal /\ exists b fd vres, Genv.find_symbol ge g = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd /\ eval_funcall function_entry2 ge m fd [cp] t m' vres.
  Proof.
    intros r g le m t le' m' out H N L. unfold callc in H. inv H. match goal with C : classify_fun _ = _ |- _ => cbn in C; injection C as <- <- <- end.
    match goal with Ev : eval_expr _ _ _ _ (Evar g _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Ev (Ee g N)) as (b & Sy & ->) end.
    repeat match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end.
    match goal with E : eval_expr _ _ _ _ (Etempvar camera._c _) ?w |- _ => assert (w = cp) by exact (tv_inv _ _ _ _ _ _ _ _ E L); subst w end.
    match goal with C : sem_cast cp _ _ _ = Some _ |- _ => cbn in C; injection C as <- end.
    split; [ reflexivity | split; [ reflexivity | ] ]. eauto 8.
  Qed.

  (* gCamera = c *)
  Lemma gc_run : forall le m t le' m' out, X e le m s_gc t le' m' out -> I0 le m -> gcam m -> le' = le /\ out = Out_normal /\ GG m m' /\ Mem.unchanged_on (fun _ _ => True) m m'.
  Proof.
    intros le m t le' m' out H J (b & Sy & Lg). pose proof J as (_ & _ & S & L). unfold s_gc in H. inv H.
    match goal with Q : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Q; [ rewrite Ee in *; discriminate | ] end.
    match goal with E : eval_expr _ _ _ _ (Etempvar camera._c _) ?w |- _ => assert (w = cp) by exact (tv_inv _ _ _ _ _ _ _ _ E L); subst w end.
    match goal with C : sem_cast cp _ _ _ = Some _ |- _ => cbn in C; injection C as <- end.
    match goal with A : assign_loc _ _ _ _ _ _ _ _ |- _ => inv A; try am_no end.
    match goal with E : access_mode _ = _ |- _ => injection E as <- end. cbn [Mem.storev] in *. change (Ptrofs.unsigned Ptrofs.zero) with 0 in *.
    match goal with Q : Genv.find_symbol _ GCID = Some ?q |- _ => assert (q = b) by congruence; subst q end.
    match goal with Q : Mem.store _ _ _ _ _ = Some _ |- _ => pose proof (store_same _ _ _ _ _ Lg Q) as U; pose proof (PK_store _ _ _ _ _ _ Q) as Pk end.
    split; [ reflexivity | split; [ reflexivity | split; [ exact (same_gg _ _ U Pk S) | exact U ] ] ].
  Qed.

  Lemma u_l : forall l, In l [U1; U2; U3; U4; U5; [Ulast; s_rdf; s_clf; s_stf; s_rdc; s_yaw; s_frm]] -> forallb ugood l = true.
  Proof. exact (proj1 (forallb_forall _ _) upd_good). Qed.
  Lemma u_1 : forall s, In s [Ulast; s_rdf; s_clf; s_stf; s_rdc; s_yaw; s_frm] -> ugood s = true.
  Proof. intros s. apply (proj1 (forallb_forall _ _)). apply u_l. cbn [In]. tauto. Qed.
  Lemma g1 : forall s le m t le' m' out, X e le m s t le' m' out -> I0 le m -> In s [Ulast; s_rdf; s_clf; s_stf; s_rdc; s_yaw; s_frm] -> out = Out_normal /\ GG m m' /\ EF e_id m m' /\ I0 le' m'.
  Proof. intros s le m t le' m' out H J I. exact (gstep s _ _ _ _ _ _ (u_1 s I) H J). Qed.
  Ltac ug := cbn [In]; tauto.

  (* the flags' store *)
  Lemma clf_val : forall le m t le' m' out f, X e le m s_clf t le' m' out -> flg m f -> exists f', flg m' f' /\ Int.testbit f' 11 = false.
  Proof.
    intros le m t le' m' out f H (b & Sy & L). unfold s_clf in H. apply sqr in H as (? & ? & ? & ? & H1 & H); [ | reflexivity ].
    apply st_i in H1 as (w & Ew & -> & -> & _). apply (gv_i _ _ _ _ _ _ Mint16signed) in Ew as (b1 & S1 & L1); [ | apply Ee; discriminate | reflexivity ].
    assert (b1 = b) by congruence. subst b1. rewrite L in L1. injection L1 as <-. inv H.
    match goal with Q : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Q; [ rewrite Ee in *; discriminate | ] end.
    match goal with E : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply bin_i in E as (u1 & u2 & E1 & E2 & Op) end.
    apply (fun Q => tv_inv _ _ _ _ _ _ _ _ Q (PTree.gss _ _ _)) in E1. subst u1.
    assert (u2 = Vint (Int.not (Int.repr 2048))).
    { inv E2; [ | match goal with Q : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Q end ]. match goal with Q : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ci_i in Q; subst end.
      match goal with Q : sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in Q; injection Q as <- end. reflexivity. }
    subst u2. apply op_and in Op. subst.
    match goal with C : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in C; cbn in C; injection C as <- end.
    match goal with A : assign_loc _ _ _ _ _ _ _ _ |- _ => inv A; try am_no end.
    match goal with E : access_mode _ = _ |- _ => injection E as <- end. cbn [Mem.storev] in *. change (Ptrofs.unsigned Ptrofs.zero) with 0 in *.
    match goal with Q : Genv.find_symbol _ FLGID = Some ?q |- _ => assert (q = b) by congruence; subst q end.
    match goal with Q : Mem.store _ _ _ _ _ = Some _ |- _ => apply Mem.load_store_same in Q; cbn [Val.load_result] in Q; rewrite Int.sign_ext_idem in Q by lia end.
    eexists. split; [ exists b; split; [ exact Sy | eassumption ] | apply clr_b11 ].
  Qed.

  (* init_camera's `if' *)
  Lemma ini_run : forall le m t le' m' out k tm sh ob rc ts f, X e le m s_ini t le' m' out -> I0 le m -> KF m -> CL m k tm sh ob rc ts -> flg m f -> (Int.testbit f 11 = false \/ k = Int.zero) ->
    out = Out_normal /\ GG m m' /\ I0 le' m' /\ CL m' k tm sh ob rc ts /\ exists f', flg m' f' /\ Int.testbit f' 11 = false.
  Proof.
    intros le m t le' m' out k tm sh ob rc ts f H J Kf C Fl Hk. unfold s_ini in H. apply sqr in H as (? & le1 & m1 & ? & H1 & H); [ | reflexivity ].
    destruct (g1 _ _ _ _ _ _ _ H1 J ltac:(ug)) as (_ & _ & _ & J1). apply st_i in H1 as (w & Ew & -> & -> & _).
    destruct Fl as (b & Sy & L). apply (gv_i _ _ _ _ _ _ Mint16signed) in Ew as (b1 & S1 & L1); [ | apply Ee; discriminate | reflexivity ].
    assert (b1 = b) by congruence. subst b1. rewrite L in L1. injection L1 as <-.
    apply if_i in H as (vb & bz & Eb & Bb & H). apply bin_i in Eb as (u1 & u2 & E1 & E2 & Op). apply ci_i in E2. subst u2.
    apply (fun Q => tv_inv _ _ _ _ _ _ _ _ Q (PTree.gss _ _ _)) in E1. subst u1. apply op_and in Op. subst vb.
    change (Some (negb (Int.eq (Int.and f (Int.repr 2048)) Int.zero)) = Some bz) in Bb. injection Bb as <-. rewrite and_b11, negb_involutive in H.
    destruct (Int.testbit f 11) eqn:B.
    2: { apply sk_i in H as (-> & -> & ->). split; [ reflexivity | split; [ exact (GG_rf _ _ _ _ _ (proj1 (proj2 (proj2 J)))) | split; [ exact J1 | split; [ exact C | ] ] ] ]. exists f. split; [ exists b; auto | exact B ]. }
    destruct Hk as [Hk | ->]; [ discriminate Hk | ].
    apply sqr in H as (? & le2 & m2 & ? & H1 & H); [ | reflexivity ]. apply callc_i in H1 as (-> & _ & bi & fd & vr & Si & Fi & Ec); [ | discriminate | exact (proj2 (proj2 (proj2 J1))) ].
    destruct (init_fun lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl bi fd Si Fi _ _ _ _ _ Kf Ec (Forall2_cons _ _ (cp_ok lp cb co HSZ nl m) (Forall2_nil _)) (proj1 (proj2 (proj2 J)))) as (F1 & S2 & _ & Fk & xx & Ix & Ex).
    pose proof (conj F1 (conj Fk S2) : GG m m2) as G1. pose proof (I0_gg _ _ _ G1 J1) as J2.
    destruct Ix as [<- | []]. destruct (CL_ef _ _ _ _ _ _ _ _ _ _ _ _ Ex eq_refl eq_refl C) as (ts1 & C2 & Ht). cbn in C2, Ht. subst ts1.
    destruct (flg_any _ _ _ Fk (ex_intro _ b (conj Sy L))) as (f1 & Fl1 & _).
    apply sqr in H as (? & le3 & m3 & ? & H1 & H); [ | reflexivity ]. destruct (clf_val _ _ _ _ _ _ _ H1 Fl1) as (f2 & Fl2 & B2).
    destruct (g1 _ _ _ _ _ _ _ H1 J2 ltac:(ug)) as (_ & G2 & E2 & J3). destruct (g1 _ _ _ _ _ _ _ H J3 ltac:(ug)) as (-> & G3 & E3 & J4).
    split; [ reflexivity | split; [ exact (GG_tr _ _ _ _ _ _ _ G1 (GG_tr _ _ _ _ _ _ _ G2 G3)) | split; [ exact J4 | split ] ] ].
    - eapply CL_id; [ exact E3 | ]. eapply CL_id; [ exact E2 | exact C2 ].
    - exact (flg_off _ _ _ (proj1 (proj2 G3)) Fl2 B2).
  Qed.

  (* after play_cutscene, or with no cutscene on *)
  Definition MID (k T s : Z) (ob rc ts : int) (m' : mem) : Prop :=
    (k = 0 /\ exists rc', (rc' = rc \/ rc' = Int.zero) /\ CL m' Int.zero (Int.repr T) (Int.repr s) ob rc' ts) \/ (0 < k /\ PLAY lp cb co k T s ob rc ts m').
  Lemma cut_run : forall le m t le' m' out k T s ob rc ts, X e le m s_cut t le' m' out -> I0 le m -> KF m -> TABS m -> 0 <= k < 256 -> ~ In k NO_CUT -> sgn16 T -> sgn16 s ->
    CL m (Int.repr k) (Int.repr T) (Int.repr s) ob rc ts -> out = Out_normal /\ GG m m' /\ I0 le' m' /\ MID k T s ob rc ts m'.
  Proof.
    intros le m t le' m' out k T s ob rc ts H J Kf Tb Hk Nk HT Hs C. unfold s_cut in H. apply sqr in H as (? & le1 & m1 & ? & H1 & H); [ | reflexivity ].
    destruct (g1 _ _ _ _ _ _ _ H1 J ltac:(ug)) as (_ & _ & _ & J1). apply st_i in H1 as (w & Ew & -> & -> & _).
    assert (Rc : rdc m = Some w) by (eapply cut_read; try exact Ew; try eassumption; exact (proj2 (proj2 (proj2 J)))). rewrite (proj1 C) in Rc. injection Rc as <-. clear Ew.
    apply if_i in H as (vb & bz & Eb & Bb & H). apply bin_i in Eb as (u1 & u2 & E1 & E2 & Op). apply ci_i in E2. subst u2.
    apply (fun Q => tv_inv _ _ _ _ _ _ _ _ Q (PTree.gss _ _ _)) in E1. subst u1. apply op_ne in Op; [ | auto ]. subst vb.
    cbn [typeof] in Bb; rewrite bvb in Bb. injection Bb as <-. rewrite (eq_z k 0 ltac:(unfold sgn16; lia) z16) in H. destruct (Z.eqb_spec k 0) as [-> | Nz]; cbn [negb] in H.
    - destruct upd_zo as (_ & Z1 & _ & Z2). destruct (zstep _ _ _ _ _ _ _ _ _ Z1 Z2 ltac:(vm_compute; reflexivity) H J1) as (-> & G1 & J2 & xx & Zx & Ex).
      split; [ reflexivity | split; [ exact G1 | split; [ exact J2 | left ] ] ]. split; [ reflexivity | ].
      destruct (CL_zo _ _ _ _ _ _ _ _ _ _ _ Ex Zx C) as (ob' & rc' & C2 & [-> | (Q & _)] & Rr); [ | discriminate Q ]. exists rc'. split; [ destruct Rr as [-> | (_ & ->)]; auto | exact C2 ].
    - apply sqr in H as (? & le2 & m2 & ? & H1 & H); [ | reflexivity ]. destruct (g1 _ _ _ _ _ _ _ H1 J1 ltac:(ug)) as (_ & G1 & E1 & J2). clear H1.
      pose proof (CL_id _ _ _ _ _ _ _ _ _ _ _ E1 C) as C2.
      assert (Kf2 : KF m2) by (eapply KF_fr; [ .. | exact Kf ]; try eassumption; [ exact (proj1 G1) | exact (proj1 (proj2 (proj2 J))) ]).
      assert (Tb2 : TABS m2) by (eapply TABS_fr; [ .. | exact Tb ]; try eassumption; [ exact (proj1 G1) | exact (proj1 (proj2 (proj2 J))) ]).
      apply sqr in H as (? & le3 & m3 & ? & H1 & H); [ | reflexivity ]. apply callc_i in H1 as (-> & _ & bi & fd & vr & Si & Fi & Ec); [ | discriminate | exact (proj2 (proj2 (proj2 J2))) ].
      destruct (play_run lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl bi fd _ _ _ _ k T s ob rc ts Si Fi Ec (proj1 (proj2 (proj2 J2))) Kf2 Tb2 ltac:(lia) Nk HT Hs C2) as (G2 & Pl).
      destruct (g1 _ _ _ _ _ _ _ H (I0_gg _ _ _ G2 J2) ltac:(ug)) as (-> & G3 & E3 & J4).
      split; [ reflexivity | split; [ exact (GG_tr _ _ _ _ _ _ _ G1 (GG_tr _ _ _ _ _ _ _ G2 G3)) | split; [ exact J4 | right ] ] ]. split; [ lia | ].
      destruct Pl as (r & xx & ts' & A1 & A2 & A3 & A4 & A5 & A6). exists r, xx, ts'. do 5 (split; [ assumption | ]). exact (CL_id _ _ _ _ _ _ _ _ _ _ _ E3 A6).
  Qed.

  (* start_cutscene(c, get_cutscene_from_mario_status(c)) *)
  Lemma sta_run : forall le m t le' m' out cu tm sh ob rc ts, X e le m (Ssequence s_get s_sta) t le' m' out -> I0 le m -> TABS m -> Int.zero_ext 8 ob = ob ->
    CL m cu tm sh ob rc ts -> out = Out_normal /\ GG m m' /\ I0 le' m' /\ exists n ob', (if Int.eq cu Int.zero then okn ob n else n = cu) /\ (ob' = ob \/ ob' = Int.zero) /\ CL m' n tm sh ob' rc ts.
  Proof.
    intros le m t le' m' out cu tm sh ob rc ts H J Tb Zo C. destruct upd_zo as (Z1 & _ & Z2 & _). apply sqr in H as (? & le1 & m1 & ? & H1 & H); [ | exact Z2 ].
    destruct (zstep _ _ _ _ _ _ _ _ _ Z1 Z2 ltac:(vm_compute; reflexivity) H1 J) as (_ & G1 & J1 & xx & Zx & Ex).
    destruct (CL_zo _ _ _ _ _ _ _ _ _ _ _ Ex Zx C) as (ob' & rc' & C2 & Ro & [-> | (Q & _)]); [ | discriminate Q ].
    assert (Q : exists n, le1 ! camera._t'5 = Some (Vint n) /\ if Int.eq cu Int.zero then okn ob n else n = cu).
    { unfold s_get in H1. inv H1. match goal with K : classify_fun _ = _ |- _ => cbn in K; injection K as <- <- <- end.
      match goal with Ev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Ev (Ee camera._get_cutscene_from_mario_status ltac:(discriminate))) as (b & Sy & ->) end.
      repeat match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end.
      match goal with E : eval_expr _ _ _ _ (Etempvar camera._c _) ?w |- _ => assert (w = cp) by exact (tv_inv _ _ _ _ _ _ _ _ E (proj2 (proj2 (proj2 J)))); subst w end.
      match goal with K : sem_cast cp _ _ _ = Some _ |- _ => cbn in K; injection K as <- end.
      match goal with Ff : Genv.find_funct _ _ = Some ?fd, Ev : eval_funcall _ _ _ ?fd _ _ _ _ |- _ =>
        destruct (get_val ob Zo lp H12 cb co HSZ Hgcb b fd Sy Ff _ _ _ _ cu Ev Tb) as (n & -> & Rn) end.
      - intros g bg Sg. exact (Plt_Ple_trans _ _ _ (HG _ _ Sg) (proj2 (proj1 (proj2 (proj2 J))))).
      - exact (Plt_Ple_trans _ _ _ Hcbnl (proj2 (proj1 (proj2 (proj2 J))))).
      - exact (proj1 C).
      - intros bo So. rewrite <- (ld_s _ _ _ _ _ So). exact (proj1 (proj2 (proj2 (proj2 C)))).
      - exists n. split; [ apply PTree.gss | exact Rn ]. }
    destruct Q as (n & Ln & Rn). clear H1.
    assert (Zn : Int.zero_ext 8 n = n).
    { destruct (Int.eq cu Int.zero); [ exact (proj1 (inl_ext ob Zo n Rn)) | subst n; exact (byte_ext _ _ _ _ (proj1 C)) ]. }
    unfold s_sta in H. inv H. match goal with K : classify_fun _ = _ |- _ => cbn in K; injection K as <- <- <- end.
    match goal with Ev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Ev (Ee camera._start_cutscene ltac:(discriminate))) as (b & Sy & ->) end.
    repeat match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end.
    match goal with E : eval_expr _ _ _ _ (Etempvar camera._c _) ?w |- _ => assert (w = cp) by exact (tv_inv _ _ _ _ _ _ _ _ E (proj2 (proj2 (proj2 J1)))); subst w end.
    match goal with E : eval_expr _ _ _ _ (Etempvar camera._t'5 _) ?w |- _ => assert (w = Vint n) by exact (tv_inv _ _ _ _ _ _ _ _ E Ln); subst w end.
    match goal with K : sem_cast cp _ _ _ = Some _ |- _ => cbn in K; injection K as <- end.
    match goal with K : sem_cast (Vint n) _ _ _ = Some _ |- _ => cbn in K; rewrite ?Zn in K; injection K as <- end.
    match goal with Ff : Genv.find_funct _ _ = Some ?fd, Ev : eval_funcall _ _ _ ?fd _ _ _ _ |- _ =>
      destruct (start_fun lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl b fd Sy Ff _ _ _ _ _ Ev Zn (proj1 (proj2 (proj2 J1)))) as (F2 & S2 & Fk2 & K1 & K2 & R2 & (K3 & K4 & K5)) end.
    pose proof (conj F2 (conj Fk2 S2) : GG m1 m') as G2. split; [ reflexivity | split; [ exact (GG_tr _ _ _ _ _ _ _ G1 G2) | split; [ exact (I0_gg _ _ _ G2 J1) | ] ] ].
    exists n, ob'. split; [ exact Rn | split; [ destruct Ro as [-> | (_ & ->)]; auto | ] ]. destruct C2 as (D1 & D2 & D3 & D4 & D5 & D6). cbn [e_obj e_rec e_id zk] in K3, K4.
    split; [ exact R2 | ]. rewrite (gk_ld _ _ _ _ _ K1), (gk_ld _ _ _ _ _ K5), (gk_ld _ _ _ _ _ K3), (gk_ld _ _ _ _ _ K4), (gk_ld _ _ _ _ _ K2). auto.
  Qed.
  End RUN.

  (* THE SHARED CELLS after update_camera *)
  Definition UPD (k T s : Z) (ob rc ts : int) (m' : mem) : Prop := (exists f, flg m' f /\ Int.testbit f 11 = false) /\ exists n ob', okn ob n /\ (ob' = ob \/ ob' = Int.zero) /\
    ((k = 0 /\ exists rc', (rc' = rc \/ rc' = Int.zero) /\ CL m' n (Int.repr T) (Int.repr s) ob' rc' ts) \/
     (0 < k /\ exists r x ts', In r play_rows /\ In x (pr_l r) /\ pr_k r = k /\ pr_s r = s /\ tsr x ts ts' /\
        CL m' (if e_cut x then n else Int.repr k) (Int.repr (fst (tl (pr_d r) (match e_tim x with Some t => t | None => T end) s)))
          (Int.repr (snd (tl (pr_d r) (match e_tim x with Some t => t | None => T end) s))) ob' (if e_cut x then Int.repr k else rc) ts')).
  Definition PRE (k T s : Z) (ob rc ts : int) (m : mem) : Prop := KF m /\ TABS m /\ gcam m /\ CL m (Int.repr k) (Int.repr T) (Int.repr s) ob rc ts
    /\ exists f, flg m f /\ (Int.testbit f 11 = false \/ k = 0).

  Lemma body_upd : forall e le m t le' m' out k T s ob rc ts, X e le m (fn_body camera.f_update_camera) t le' m' out -> (forall x, x <> camera._filler -> e ! x = None) ->
    I0 e le m -> PRE k T s ob rc ts m -> 0 <= k < 256 -> ~ In k NO_CUT -> sgn16 T -> sgn16 s -> Int.zero_ext 8 ob = ob ->
    out = Out_normal /\ GG m m' /\ UPD k T s ob rc ts m'.
  Proof.
    intros e le m t le' m' out k T s ob rc ts H Ee J (Kf & Tb & Gc & C & f & Fl & Hf) Hk Nk HT Hs Zo. rewrite upd_eq in H.
    assert (S0 : St m) by exact (proj1 (proj2 (proj2 J))).
    assert (Fr : forall a b, GG a b -> St a -> KF a /\ TABS a -> KF b /\ TABS b).
    { intros a b G Sa (K1 & K2). split; [ eapply KF_fr; [ .. | exact K1 ] | eapply TABS_fr; [ .. | exact K2 ] ]; try eassumption; exact (proj1 G). }
    (* gCamera = c *)
    apply sqr in H as (? & le0 & m0 & ? & H1 & H); [ | reflexivity ]. destruct (gc_run e Ee _ _ _ _ _ _ H1 J Gc) as (-> & _ & G0 & U). clear H1.
    assert (Od : olds nl m m0) by (intros b ch z L; exact (st_old _ _ ch b z U S0 L)).
    pose proof (CL_old lp cb co nl HG Hcbnl _ _ _ _ _ _ _ _ Od C) as C0. pose proof (Fr _ _ G0 S0 (conj Kf Tb)) as KT0. pose proof (I0_gg _ _ _ _ G0 J) as J0.
    assert (Fl0 : flg m0 f) by (destruct Fl as (b & Sy & L); exists b; split; [ exact Sy | rewrite (Od b _ _ (HG _ _ Sy)); exact L ]).
    clear C Kf Tb J Od U Fl.
    (* U1 *)
    destruct (usq e _ _ _ _ _ _ _ _ (u_l U1 ltac:(cbn [In]; tauto)) H J0) as (le1 & m1 & t1 & G1 & E1 & J1 & H1). clear H. pose proof (CL_id _ _ _ _ _ _ _ _ _ _ _ E1 C0) as C1.
    pose proof (Fr _ _ G1 (proj1 (proj2 (proj2 J0))) KT0) as KT1. destruct (flg_any _ _ _ (proj1 (proj2 G1)) Fl0) as (f1 & Fl1 & B1).
    assert (Hf1 : Int.testbit f1 11 = false \/ Int.repr k = Int.zero).
    { destruct Hf as [Hf | ->]; [ left | right; reflexivity ]. destruct (Int.testbit f1 11); [ rewrite (B1 eq_refl) in Hf; discriminate Hf | reflexivity ]. }
    (* init_camera *)
    apply sqr in H1 as (? & le2 & m2 & ? & H1 & H); [ | vm_compute; reflexivity ].
    destruct (ini_run e Ee _ _ _ _ _ _ _ _ _ _ _ _ _ H1 J1 (proj1 KT1) C1 Fl1 Hf1) as (_ & G2 & J2 & C2 & f2 & Fl2 & B2). clear H1 Fl1 B1 Hf1.
    pose proof (Fr _ _ G2 (proj1 (proj2 (proj2 J1))) KT1) as KT2.
    (* U2 *)
    destruct (usq e _ _ _ _ _ _ _ _ (u_l U2 ltac:(cbn [In]; tauto)) H J2) as (le3 & m3 & t3 & G3 & E3 & J3 & H1). clear H. pose proof (CL_id _ _ _ _ _ _ _ _ _ _ _ E3 C2) as C3.
    pose proof (Fr _ _ G3 (proj1 (proj2 (proj2 J2))) KT2) as KT3.
    (* camera_course_processing *)
    apply sqr in H1 as (? & le4 & m4 & ? & H1 & H); [ | reflexivity ].
    apply (callc_i e Ee) in H1 as (-> & _ & bi & fd & vr & Si & Fi & Ec); [ | discriminate | exact (proj2 (proj2 (proj2 J3))) ].
    destruct (course_fun lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl bi fd Si Fi _ _ _ _ _ (proj1 KT3) Ec (Forall2_cons _ _ (cp_ok lp cb co HSZ nl m3) (Forall2_nil _)) (proj1 (proj2 (proj2 J3)))) as (F4 & S4 & _ & Fk4 & xx & Ix & E4).
    pose proof (conj F4 (conj Fk4 S4) : GG m3 m4) as G4. destruct Ix as [<- | []]. pose proof (CL_id _ _ _ _ _ _ _ _ _ _ _ E4 C3) as C4. pose proof (I0_gg _ _ _ _ G4 J3) as J4.
    pose proof (Fr _ _ G4 (proj1 (proj2 (proj2 J3))) KT3) as KT4.
    (* U3 *)
    destruct (usq e _ _ _ _ _ _ _ _ (u_l U3 ltac:(cbn [In]; tauto)) H J4) as (le5 & m5 & t5 & G5 & E5 & J5 & H1). clear H. pose proof (CL_id _ _ _ _ _ _ _ _ _ _ _ E5 C4) as C5.
    pose proof (Fr _ _ G5 (proj1 (proj2 (proj2 J4))) KT4) as KT5.
    (* the cutscene *)
    apply sqr in H1 as (? & le6 & m6 & ? & H1 & H); [ | vm_compute; reflexivity ].
    destruct (cut_run e Ee _ _ _ _ _ _ _ _ _ _ _ _ H1 J5 (proj1 KT5) (proj2 KT5) Hk Nk HT Hs C5) as (_ & G6 & J6 & Md). clear H1.
    pose proof (Fr _ _ G6 (proj1 (proj2 (proj2 J5))) KT5) as KT6.
    (* U4 *)
    destruct (usq e _ _ _ _ _ _ _ _ (u_l U4 ltac:(cbn [In]; tauto)) H J6) as (le7 & m7 & t7 & G7 & E7 & J7 & H1). clear H.
    pose proof (Fr _ _ G7 (proj1 (proj2 (proj2 J6))) KT6) as KT7.
    (* start_cutscene, then U5 *)
    apply sqr in H1 as (? & le8 & m8 & ? & H1 & H); [ | reflexivity ].
    assert (Fin : forall cu tm sh rc0 ts0, CL m6 cu tm sh ob rc0 ts0 -> out = Out_normal /\ GG m m' /\ (exists f, flg m' f /\ Int.testbit f 11 = false) /\
      exists n ob', (if Int.eq cu Int.zero then okn ob n else n = cu) /\ (ob' = ob \/ ob' = Int.zero) /\ CL m' n tm sh ob' rc0 ts0).
    { intros cu tm sh rc0 ts0 C6. pose proof (CL_id _ _ _ _ _ _ _ _ _ _ _ E7 C6) as C7.
      destruct (sta_run e Ee _ _ _ _ _ _ _ _ _ _ _ _ H1 J7 (proj2 KT7) Zo C7) as (_ & G8 & J8 & n & ob' & Rn & Ro & C8).
      destruct (usq e _ _ _ _ _ _ _ _ (u_l U5 ltac:(cbn [In]; tauto)) H J8) as (le9 & m9 & t9 & G9 & E9 & J9 & H9).
      destruct (gstep e _ _ _ _ _ _ _ (u_1 Ulast ltac:(cbn [In]; tauto)) H9 J9) as (-> & G10 & E10 & _).
      assert (Gt : GG m2 m').
      { refine (GG_tr _ _ _ _ _ _ _ G3 (GG_tr _ _ _ _ _ _ _ G4 (GG_tr _ _ _ _ _ _ _ G5 (GG_tr _ _ _ _ _ _ _ G6 _)))). exact (GG_tr _ _ _ _ _ _ _ G7 (GG_tr _ _ _ _ _ _ _ G8 (GG_tr _ _ _ _ _ _ _ G9 G10))). }
      split; [ reflexivity | split; [ exact (GG_tr _ _ _ _ _ _ _ G0 (GG_tr _ _ _ _ _ _ _ G1 (GG_tr _ _ _ _ _ _ _ G2 Gt))) | split ] ].
      - exact (flg_off _ _ _ (proj1 (proj2 Gt)) Fl2 B2).
      - exists n, ob'. split; [ exact Rn | split; [ exact Ro | ] ]. eapply CL_id; [ exact E10 | ]. eapply CL_id; [ exact E9 | exact C8 ]. }
    clear H H1. destruct Md as [(-> & rc' & Rr & C6) | (Kp & r & xx & ts' & A1 & A2 & A3 & A4 & A5 & C6)].
    - destruct (Fin _ _ _ _ _ C6) as (Q1 & Q2 & Q3 & n & ob' & Rn & Ro & C7). rewrite Int.eq_true in Rn. split; [ exact Q1 | split; [ exact Q2 | split; [ exact Q3 | ] ] ].
      exists n, ob'. split; [ exact Rn | split; [ exact Ro | left ] ]. split; [ reflexivity | ]. exists rc'. auto.
    - destruct (Fin _ _ _ _ _ C6) as (Q1 & Q2 & Q3 & n & ob' & Rn & Ro & C7). split; [ exact Q1 | split; [ exact Q2 | split; [ exact Q3 | ] ] ].
      exists (if e_cut xx then n else ob), ob'. destruct (e_cut xx) eqn:Ecu.
      + rewrite Int.eq_true in Rn. split; [ exact Rn | split; [ exact Ro | right ] ]. split; [ exact Kp | ]. exists r, xx, ts'. rewrite Ecu. auto 10.
      + change Int.zero with (Int.repr 0) in Rn. rewrite (eq_z k 0 ltac:(unfold sgn16; lia) z16) in Rn. rewrite (proj2 (Z.eqb_neq k 0)) in Rn by lia. subst n.
        split; [ right; reflexivity | split; [ exact Ro | right ] ]. split; [ exact Kp | ]. exists r, xx, ts'. rewrite Ecu. auto 10.
  Qed.

  Theorem upd_run : forall b fd m t m' vres k T s ob rc ts, Genv.find_symbol ge camera._update_camera = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd [cp] t m' vres -> St m -> PRE k T s ob rc ts m ->
    0 <= k < 256 -> ~ In k NO_CUT -> sgn16 T -> sgn16 s -> Int.zero_ext 8 ob = ob -> GG m m' /\ gcam m' /\ UPD k T s ob rc ts m'.
  Proof.
    intros b fd m t m' vres k T s ob rc ts Sy Ff H S Pr Hk Nk HT Hs Zo.
    assert (fd = Internal camera.f_update_camera) by (eapply (find_int lp H12 _ 34%nat); try exact Sy; try exact Ff; try reflexivity; vm_compute; reflexivity). subst fd.
    destruct upd_tc as (_ & _ & Tc & Lv).
    assert (Fo : forall m1 f, olds nl m m1 -> flg m f -> flg m1 f) by (intros m1 f O (b0 & S0 & L); exists b0; split; [ exact S0 | rewrite (O b0 _ _ (HG _ _ S0)); exact L ]).
    assert (Q : FR XP2 m m' /\ St m' /\ vokm m' fN vres /\ FK m m' /\ UPD k T s ob rc ts m').
    { eapply (body_rel lp cb co Hgcb nl HG camera.f_update_camera [fC cf_SZ] fN ulv utc (PRE k T s ob rc ts) (fun _ m2 => UPD k T s ob rc ts m2) (eq_sym Lv) Tc);
        [ exact H | | exact S | | | ].
      - constructor; [ exact (cp_ok lp cb co HSZ nl m) | constructor ].
      - intros m1 O. destruct Pr as (Kf & Tb & (b0 & Sg & Lg) & C & f & Fl & Hf). split; [ | split; [ | split; [ | split ] ] ].
        + intros x ch z v b1 I Sx. rewrite (O b1 ch z (HG _ _ Sx)). exact (Kf x ch z v b1 I Sx).
        + eapply TABS_old; [ .. | exact Tb ]; eassumption.
        + exists b0. split; [ exact Sg | rewrite (O b0 _ _ (HG _ _ Sg)); exact Lg ].
        + eapply CL_old; [ .. | exact C ]; eassumption.
        + exists f. split; [ exact (Fo _ _ O Fl) | exact Hf ].
      - intros m1 m2 _ O ((f & (b0 & S0 & L) & B) & n & ob' & Rn & Ro & D). split.
        { exists f. split; [ exists b0; split; [ exact S0 | rewrite (O b0 _ _ (HG _ _ S0)); exact L ] | exact B ]. }
        exists n, ob'. split; [ exact Rn | split; [ exact Ro | ] ]. destruct D as [(A & rc' & Rr & C) | (Kp & r & x & ts' & A1 & A2 & A3 & A4 & A5 & C)]; [ left | right ].
        + split; [ exact A | ]. exists rc'. split; [ exact Rr | eapply CL_old; [ .. | exact C ]; eassumption ].
        + split; [ exact Kp | ]. exists r, x, ts'. do 5 (split; [ assumption | ]). eapply CL_old; [ .. | exact C ]; eassumption.
      - intros e le m0 t0 le' m2 out Xb Bp Pr0 K0 P0 S0.
        assert (Ee : forall x, x <> camera._filler -> e ! x = None).
        { intros x N. destruct (e ! x) as [[b0 ty]|] eqn:E; [ | reflexivity ]. destruct (proj1 K0 _ _ _ E) as (Q & _). unfold ulv in Q. cbn [mem_idf existsb] in Q. rewrite orb_false_r in Q. apply Pos.eqb_eq in Q. contradiction. }
        change (fn_params camera.f_update_camera) with [(camera._c, tptr (Tstruct camera._Camera noattr))] in Bp. apply bind_c in Bp as (Bc & _).
        destruct (body_upd _ _ _ _ _ _ _ k T s ob rc ts Xb Ee (conj K0 (conj P0 (conj S0 Bc))) Pr0 Hk Nk HT Hs Zo) as (-> & (F1 & Fk1 & S1) & Pl).
        exact (conj F1 (conj S1 (conj I (conj Fk1 Pl)))). }
    destruct Q as (A & B & _ & D & Pl). split; [ exact (conj A (conj D B)) | split; [ | exact Pl ] ].
    destruct Pr as (_ & _ & Gc & _). exact (gcam_gk _ _ (conj A (conj D B)) Gc).
  Qed.
End UPD.
