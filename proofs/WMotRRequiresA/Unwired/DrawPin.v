(* ======================================================================= *)
(* DrawPin.v (unwired: waits for the drawing calls in the frame,             *)
(* docs/drawing-plan.md) -- the three functions DrawMenu.SPm takes by         *)
(* contract that have a body, from that body.  Two of them write a cell the   *)
(* walk may not touch as a whole: gCameraMovementFlags, one bit, and Mario's  *)
(* numLives.                                                                  *)
(*   XL    the statements that do so: t = g; g = t op c   and                 *)
(*         a = gMarioState; ..; a->numLives = ..                              *)
(*   chkX  DrawWalk's check with XL statements allowed outside loops          *)
(*   SR0, JX0  what the sound and matrix calls write, and what they keep      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require ingame_menu game_init memory camera level_update save_file audio_external mario_actions_cutscene.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs Require MtxfBody.
From SM64.Proofs.WMotRRequiresA Require FootWalk PollFlank RenderAnim.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawHud DrawMenu.
Import ListNotations.
Local Open Scope Z_scope.
Module FW := FootWalk.
Module IM := ingame_menu.
Set Default Timeout 60.

Section CHKX.
  Variables (SP : list (ident * list acls)) (T : tab) (lv fl sl : list ident).
  Definition free_t (t : ident) : bool := mem_id t fl && negb (mem_id t sl).
  Definition bitop (t : ident) (r : expr) : bool :=
    match r with
    | Ebinop Oand (Etempvar u (Tint I16 Signed _)) (Eunop Onotint (Econst_int c (Tint I32 Signed _)) (Tint I32 Signed _)) (Tint I32 Signed _)
    | Ebinop Oor (Etempvar u (Tint I16 Signed _)) (Econst_int c (Tint I32 Signed _)) (Tint I32 Signed _) =>
        Pos.eqb u t && negb (Int.testbit c 11)
    | _ => false
    end.
  Definition XL (s : statement) : bool :=
    match s with
    | Ssequence (Sset t (Evar g (Tint I16 Signed _))) (Sassign (Evar h (Tint I16 Signed _)) r) =>
        free_t t && Pos.eqb g camera._gCameraMovementFlags && Pos.eqb h camera._gCameraMovementFlags && negb (mem_id g lv) && bitop t r
    | Ssequence (Sset t (Evar g (Tpointer _ _))) (Ssequence (Sset t1 _) (Ssequence (Sset t2 _)
        (Sassign (Efield (Ederef (Etempvar u _) (Tstruct st _)) f (Tint I8 Signed _)) _))) =>
        free_t t && free_t t1 && free_t t2 && Pos.eqb u t && negb (Pos.eqb t t1) && negb (Pos.eqb t t2) && negb (mem_id g lv)
        && Pos.eqb g IM._gMarioState && Pos.eqb st IM._MarioState && Pos.eqb f IM._numLives
    | _ => false
    end.
  Fixpoint chkX (s : statement) : bool :=
    XL s || chk WGm PGm [] SP T lv fl [] sl false s ||
    match s with
    | Ssequence a b | Sifthenelse _ a b => chkX a && chkX b
    | _ => false
    end.
End CHKX.
(* ex: temps the XL statements set, left untracked *)
Definition rowX (SP : list (ident * list acls)) (T : tab) (ex : list ident) (f : Clight.function) : bool :=
  let fl := ex ++ fl_of WGm PGm T (r0 f) in let sl := sl_of PGm (r0 f) in par_chk (r0 f) fl sl && chkX SP T (lvsF f) fl sl (fn_body f).
Definition cam_ex : list ident := [camera._t'6; camera._t'7; camera._t'13].
Definition coins_ex : list ident := [IM._t'13; IM._t'14; IM._t'15].
Lemma cam_X : rowX [] [] cam_ex camera.f_set_cam_angle = true.
Proof. vm_compute. reflexivity. Qed.
Lemma coins_X : rowX SP0 T1 coins_ex IM.f_print_hud_course_complete_coins = true.
Proof. vm_compute. reflexivity. Qed.

Section PIN.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable bm : block.
  Variable m0 : mem.
  Variable SR0 : block -> Z -> Prop.
  Variable JX0 : mem -> Prop.
  Definition Fl (b : block) : Prop := Genv.find_symbol ge camera._gCameraMovementFlags = Some b.
  Definition SX (b : block) (z : Z) : Prop := Fl b \/ (b = bm /\ z = 173).
  Definition SRm (b : block) (z : Z) : Prop := SR0 b z \/ SX b z.
  Definition FLG (m m' : mem) : Prop := forall b f, Fl b -> Mem.load Mint16signed m b 0 = Some (Vint f) ->
    exists f', Mem.load Mint16signed m' b 0 = Some (Vint f') /\ Int.testbit f' 11 = Int.testbit f 11.
  Definition MS (m : mem) : Prop := forall b, Genv.find_symbol ge IM._gMarioState = Some b -> Mem.load Mint32 m b 0 = Some (Vptr bm Ptrofs.zero).
  Definition JXm (m : mem) : Prop := JX0 m /\ FLG m0 m /\ MS m.
  Notation RM := (Rel lp WP WGm PGm [] m0 SRm JXm).
  Notation RZ := (Rel lp WP WGm PGm [] m0 SR0 JX0).
  Notation IV := (Inv lp WP PGm [] m0 JXm).
  Notation Rc := (R lp WGm PGm m0).

  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hcs : forall id co, (prog_comp_env IM.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hs0 : forall g b z, In g [camera._gCameraMovementFlags; IM._gMarioState] -> Genv.find_symbol ge g = Some b -> ~ SR0 b z.
  Hypothesis Hjx0 : forall m m', Mem.unchanged_on (fun b z => Rc b z /\ ~ SX b z) m m' -> JX0 m -> JX0 m'.

  Lemma pins_ok : disj [camera._gCameraMovementFlags; IM._gMarioState; level_update._gMarioStates] (WGm ++ PGm) = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma pin_R : forall g b z, In g [camera._gCameraMovementFlags; IM._gMarioState; level_update._gMarioStates] -> Genv.find_symbol ge g = Some b -> Rc b z.
  Proof.
    intros g b z I S. split.
    - intros [ (w & Iw & Sw) | F ]; [ exact (disj_ne lp _ _ _ _ _ pins_ok I (in_or_app _ _ _ (or_introl Iw)) S Sw) | exact (F (Hglob _ _ S)) ].
    - intros (w & Iw & Sw). exact (disj_ne lp _ _ _ _ _ pins_ok I (in_or_app _ _ _ (or_intror Iw)) S Sw).
  Qed.
  Lemma sym_ne : forall g h b, Genv.find_symbol ge g = Some b -> Genv.find_symbol ge h = Some b -> Pos.eqb g h = true.
  Proof. intros g h b S S'. apply Pos.eqb_eq. exact (Genv.genv_vars_inj _ _ _ S S'). Qed.

  Lemma JXm_un : forall m m', Mem.unchanged_on Rc m m' -> JXm m -> JXm m'.
  Proof.
    intros m m' U (J & F & M). split; [ | split ].
    - refine (Hjx0 _ _ _ J). eapply Mem.unchanged_on_implies; [ exact U | intros b z (H & _) _; exact H ].
    - intros b f S L. destruct (F b f S L) as (f' & L' & E). exists f'. split; [ | exact E ].
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L' ]. intros i _. exact (pin_R _ _ _ ltac:(left; reflexivity) S).
    - intros b S. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact (M b S) ]. intros i _. exact (pin_R _ _ _ ltac:(right; left; reflexivity) S).
  Qed.

  (* a contract of the sound and matrix calls, with the two cells added *)
  Lemma lift0 : forall m m', IV m -> (Inv lp WP PGm [] m0 JX0 m -> RZ m m') -> RM m m'.
  Proof.
    intros m m' [ N P G (J & F & M) ] H. destruct (H (Build_Inv _ _ _ _ _ _ _ N P G J)) as ([ N' P' G' J' ] & U).
    assert (K : forall g b z, In g [camera._gCameraMovementFlags; IM._gMarioState] -> Genv.find_symbol ge g = Some b -> Q lp WGm PGm m0 SR0 b z).
    { intros g b z I S. split; [ exact (Hglob _ _ S) | split; [ | exact (Hs0 _ _ _ I S) ] ]. apply (pin_R g); [ | exact S ].
      destruct I as [ <- | [ <- | [] ] ]; [ left | right; left ]; reflexivity. }
    split.
    - constructor; [ exact N' | exact P' | exact G' | split; [ exact J' | split ] ].
      + intros b f S L. destruct (F b f S L) as (f' & L' & E). exists f'. split; [ | exact E ].
        apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L' ]. intros i _. exact (K _ _ _ ltac:(left; reflexivity) S).
      + intros b S. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact (M b S) ]. intros i _. exact (K _ _ _ ltac:(right; left; reflexivity) S).
    - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z (V & H1 & H2) _. split; [ exact V | split; [ exact H1 | ] ]. intros X. exact (H2 (or_introl X)).
  Qed.

  (* a step that writes only the two cells and keeps bit 11 *)
  Lemma sx_step : forall m m', IV m -> Mem.unchanged_on (fun b z => ~ SX b z) m m' -> FLG m m' -> RM m m'.
  Proof.
    intros m m' I U B.
    assert (N : forall g b z, Genv.find_symbol ge g = Some b -> mem_id g [camera._gCameraMovementFlags; level_update._gMarioStates] = false -> ~ SX b z).
    { intros g b z S E [ X | (-> & _) ]; [ pose proof (sym_ne _ _ _ S X) as Y | pose proof (sym_ne _ _ _ S Hbm) as Y ];
        unfold mem_id in E; cbn [existsb] in E; rewrite Y in E; [ | rewrite orb_true_r in E ]; discriminate E. }
    split.
    - destruct I as [ Nb P G (J & F & M) ]. constructor.
      + exact (Ple_trans _ _ _ Nb (Mem.unchanged_on_nextblock _ _ _ U)).
      + intros g b Ig S. destruct (P g b Ig S) as (v & L & Sv). exists v. split; [ | exact Sv ].
        apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i _. apply (N g _ _ S).
        destruct Ig as [ <- | [ <- | [] ] ]; vm_compute; reflexivity.
      + intros g b v [].
      + split; [ | split ].
        * refine (Hjx0 _ _ _ J). eapply Mem.unchanged_on_implies; [ exact U | intros b z (_ & H) _; exact H ].
        * intros b f S L. destruct (F b f S L) as (f' & L' & E). destruct (B b f' S L') as (f2 & L2 & E2). exists f2. split; [ exact L2 | congruence ].
        * intros b S. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact (M b S) ]. intros i _. apply (N _ _ _ S). vm_compute. reflexivity.
    - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z (_ & _ & H) _ X. exact (H (or_intror X)).
  Qed.
  Lemma flg_off : forall m m', Mem.unchanged_on (fun b _ => b <> bm) m m' -> FLG m m'.
  Proof.
    intros m m' U b f S L. exists f. split; [ | reflexivity ]. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ].
    intros i _ ->. pose proof (sym_ne _ _ _ S Hbm) as Y. vm_compute in Y. discriminate Y.
  Qed.

  Lemma bitop_ok : forall e le m t r v w, bitop t r = true -> le ! t = Some w -> eval_expr ge e le m r v ->
    typeof r = Tint I32 Signed (attr_of_type (typeof r)) /\ exists f f', w = Vint f /\ v = Vint f' /\ Int.testbit f' 11 = Int.testbit f 11.
  Proof.
    intros e le m t r v w B Lt E.
    Ltac nolv := match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => solve [ inv L ] end.
    destruct r as [ | | | | | | | | | op r1 r2 rt | | | | ]; try discriminate B.
    assert (W : 0 <= 11 < Int.zwordsize) by (vm_compute; split; congruence).
    destruct op; try discriminate B; destruct r1 as [ | | | | | u ut | | | | | | | | ]; try discriminate B;
      destruct ut as [ | [] [] ua | | | | | | | ]; try discriminate B.
    - destruct r2 as [ | | | | | | | | [] r3 r3t | | | | | ]; try discriminate B. destruct r3 as [ c ct | | | | | | | | | | | | | ]; try discriminate B.
      destruct ct as [ | [] [] ca | | | | | | | ]; try discriminate B. destruct r3t as [ | [] [] r3a | | | | | | | ]; try discriminate B.
      destruct rt as [ | [] [] ra | | | | | | | ]; try discriminate B. cbn [bitop] in B. apply andb_prop in B as (B1 & B2). apply Pos.eqb_eq in B1. apply negb_true_iff in B2. subst u.
      split; [ reflexivity | ]. inv E; [ | nolv ].
      match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | nolv ] end.
      match goal with X : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ => inv X; [ | nolv ] end.
      match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | nolv ] end.
      match goal with X : le ! t = Some ?z |- _ => rewrite Lt in X; injection X as -> end.
      match goal with X : sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in X; injection X as <- end.
      match goal with X : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in X; unfold sem_and, sem_binarith in X; cbn in X end.
      match goal with X : context [ sem_cast ?z _ _ _ ] |- _ => destruct z; cbn in X; try discriminate X; injection X as <- end.
      eexists; eexists; split; [ reflexivity | split; [ reflexivity | ] ]. rewrite Int.bits_and, Int.bits_not, B2 by exact W. apply andb_true_r.
    - destruct r2 as [ c ct | | | | | | | | | | | | | ]; try discriminate B. destruct ct as [ | [] [] ca | | | | | | | ]; try discriminate B.
      destruct rt as [ | [] [] ra | | | | | | | ]; try discriminate B. cbn [bitop] in B. apply andb_prop in B as (B1 & B2). apply Pos.eqb_eq in B1. apply negb_true_iff in B2. subst u.
      split; [ reflexivity | ]. inv E; [ | nolv ].
      match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | nolv ] end.
      match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | nolv ] end.
      match goal with X : le ! t = Some ?z |- _ => rewrite Lt in X; injection X as -> end.
      match goal with X : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in X; unfold sem_or, sem_binarith in X; cbn in X end.
      match goal with X : context [ sem_cast ?z _ _ _ ] |- _ => destruct z; cbn in X; try discriminate X; injection X as <- end.
      eexists; eexists; split; [ reflexivity | split; [ reflexivity | ] ]. rewrite Int.bits_or, B2 by exact W. apply orb_false_r.
  Qed.

  Section EX.
    Variables (SP : list (ident * list acls)) (T : tab) (lv fl sl : list ident) (e : env).
    Hypothesis HE : FW.Env lp WGm m0 lv e.
    Notation P := (Pt lp WP WGm m0 fl [] sl).
    Lemma set_free : forall le t v, free_t fl sl t = true -> P le -> P (PTree.set t v le).
    Proof.
      intros le t v F H. apply andb_prop in F as (F1 & F2). apply negb_true_iff in F2.
      apply (Pt_set lp WP WGm m0 _ _ _ _ _ _ H); intros X; [ congruence | discriminate X | congruence ].
    Qed.
    Lemma glv : forall le m g ty loc ofs bf, mem_id g lv = false -> eval_lvalue ge e le m (Evar g ty) loc ofs bf ->
      Genv.find_symbol ge g = Some loc /\ ofs = Ptrofs.zero /\ bf = Full.
    Proof. exact (glob_lv lp WGm m0 lv e HE). Qed.
    Lemma fo_lives : forall co, (genv_cenv ge) ! IM._MarioState = Some co -> field_offset ge IM._numLives (co_members co) = OK (173, Full).
    Proof. apply (RenderAnim.fo_ok_lift (prog_comp_env IM.prog)); [ vm_compute; reflexivity | exact Hcs ]. Qed.

    Lemma XL_flag : forall le m t g ga h ha r tr le' m' out, free_t fl sl t = true -> g = camera._gCameraMovementFlags -> h = camera._gCameraMovementFlags ->
      mem_id g lv = false -> bitop t r = true -> IV m -> P le ->
      exec_stmt function_entry2 ge e le m (Ssequence (Sset t (Evar g (Tint I16 Signed ga))) (Sassign (Evar h (Tint I16 Signed ha)) r)) tr le' m' out ->
      RM m m' /\ P le'.
    Proof.
      intros le m t g ga h ha r tr le' m' out F Eg Eh Nl B I HP E. subst h. pose proof Nl as Nl'. rewrite Eg in Nl'.
      inv E; match goal with X : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv X end; [ | congruence ].
      match goal with X : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv X end.
      split; [ | exact (set_free _ _ _ F HP) ].
      match goal with X : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => destruct (glv _ _ _ _ _ _ _ Nl' X) as (Sb & -> & ->) end.
      match goal with X : eval_expr _ _ _ _ (Evar _ _) ?w |- _ => rename X into Er; rename w into w0 end.
      inv Er. match goal with X : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => destruct (glv _ _ _ _ _ _ _ Nl X) as (Sb' & -> & ->) end.
      rewrite Sb in Sb'. injection Sb' as <-.
      match goal with X : deref_loc _ _ _ _ _ _ |- _ => inv X; cbn [typeof access_mode] in *; try discriminate end.
      match goal with X : By_value _ = By_value _ |- _ => injection X as <- end. cbn [Mem.loadv] in *.
      match goal with X : eval_expr _ _ _ _ r _ |- _ => destruct (bitop_ok _ _ _ _ _ _ _ B (PTree.gss _ _ _) X) as (Ty & f & f' & -> & -> & Bt) end.
      match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => rename X into As end. pose proof (assign_off lp _ _ _ _ _ _ _ As) as U.
      apply (sx_step _ _ I).
      - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z N _ ->. exact (N (or_introl Sb)).
      - intros b f1 S L. unfold Fl in S. rewrite Sb in S. injection S as <-.
        match goal with X : sem_cast _ _ _ _ = Some _ |- _ => rewrite Ty in X; cbn in X; injection X as <- end.
        inv As; cbn [access_mode] in *; try discriminate. match goal with X : By_value _ = By_value _ |- _ => injection X as <- end.
        match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in X; rewrite Ptrofs.unsigned_zero in X; pose proof (Mem.load_store_same _ _ _ _ _ _ X) as L2 end.
        rewrite Ptrofs.unsigned_zero in *. match goal with X : Mem.load ?c ?mm ?bb 0 = Some (Vint f), Y : Mem.load ?c ?mm ?bb 0 = Some (Vint f1) |- _ => rewrite X in Y; injection Y as -> end.
        eexists. split; [ exact L2 | ]. cbn [Val.load_result]. rewrite !Int.bits_sign_ext by (vm_compute; split; congruence). destruct (zlt 11 16); [ exact Bt | lia ].
    Qed.
    Lemma XL_lives : forall le m t g ty ta t1 a1 t2 a2 uty sa ia si c tr le' m' out, free_t fl sl t = true -> free_t fl sl t1 = true -> free_t fl sl t2 = true ->
      t <> t1 -> t <> t2 -> mem_id g lv = false -> g = IM._gMarioState -> IV m -> P le ->
      exec_stmt function_entry2 ge e le m (Ssequence (Sset t (Evar g (Tpointer ty ta))) (Ssequence (Sset t1 a1) (Ssequence (Sset t2 a2)
        (Sassign (Efield (Ederef (Etempvar t uty) (Tstruct IM._MarioState sa)) IM._numLives (Tint I8 si ia)) c)))) tr le' m' out ->
      RM m m' /\ P le'.
    Proof.
      intros le m t g ty ta t1 a1 t2 a2 uty sa ia si c tr le' m' out F F1 F2 N1 N2 Nl Eg I HP E.
      repeat match goal with
      | X : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv X; try congruence
      | X : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv X
      | X : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv X; try congruence
      end.
      split; [ | exact (set_free _ _ _ F2 (set_free _ _ _ F1 (set_free _ _ _ F HP))) ].
      match goal with X : eval_expr _ _ _ _ (Evar _ _) ?w |- _ => rename X into Er end.
      inv Er. match goal with X : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => destruct (glv _ _ _ _ _ _ _ Nl X) as (Sb' & -> & ->) end.
      match goal with X : deref_loc _ _ _ _ _ _ |- _ => inv X; cbn [typeof access_mode] in *; try discriminate end.
      match goal with X : By_value _ = By_value _ |- _ => injection X as <- end. cbn [Mem.loadv] in *. rewrite Ptrofs.unsigned_zero in *.
      match goal with X : Mem.load Mptr _ _ 0 = Some _ |- _ => change Mptr with Mint32 in X; pose proof (proj2 (proj2 (i_jx _ _ _ _ _ _ _ I)) _ Sb') as Y; rewrite Y in X; injection X as <- end.
      match goal with X : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => rename X into El end.
      assert (X : loc = bm /\ ofs = Ptrofs.repr 173 /\ bf = Full).
      { assert (Er2 : forall w, eval_expr ge e (PTree.set t2 v1 (PTree.set t1 v0 (PTree.set t (Vptr bm Ptrofs.zero) le))) m2
          (Ederef (Etempvar t uty) (Tstruct IM._MarioState sa)) w -> w = Vptr bm Ptrofs.zero).
        { intros w E. inv E. match goal with X : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv X end.
          match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end ] end.
          match goal with X : _ ! t = Some _ |- _ => rewrite !PTree.gso in X by congruence; rewrite PTree.gss in X; injection X as <- <- end.
          match goal with X : deref_loc _ _ _ _ _ _ |- _ => inv X; cbn [typeof access_mode] in *; congruence end. }
        inv El; cbn [typeof] in *; try congruence.
        match goal with X : Tstruct _ _ = Tstruct _ _ |- _ => injection X as <- <- end.
        match goal with X : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => apply Er2 in X; injection X as -> -> end.
        match goal with X : (genv_cenv _) ! _ = Some _, Y : field_offset _ _ _ = OK _ |- _ => rewrite (fo_lives _ X) in Y; injection Y as <- <- end.
        repeat split. }
      destruct X as (-> & -> & ->). match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => rename X into As end.
      apply (sx_step _ _ I); [ | exact (flg_off _ _ (assign_off lp _ _ _ _ _ _ _ As)) ].
      inv As; destruct si; cbn [typeof access_mode] in *; try discriminate.
      all: match goal with X : By_value _ = By_value _ |- _ => injection X as <- end.
      all: match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in X; refine (Mem.store_unchanged_on _ _ _ _ _ _ _ X _) end.
      all: intros i Hi N; apply N; right; split; [ reflexivity | ]; change (Ptrofs.unsigned (Ptrofs.repr 173)) with 173 in Hi; cbn in Hi; lia.
    Qed.
    Lemma XL_ok : forall s le m tr le' m' out, XL lv fl sl s = true -> IV m -> P le -> exec_stmt function_entry2 ge e le m s tr le' m' out -> RM m m' /\ P le'.
    Proof.
      intros s le m tr le' m' out H I HP E. unfold XL in H.
      repeat match type of H with (match ?x with _ => _ end) = true => destruct x; try discriminate H end;
        repeat match goal with X : (_ && _)%bool = true |- _ => apply andb_prop in X as [? ?] end;
        repeat match goal with X : negb _ = true |- _ => apply negb_true_iff in X | X : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in X | X : Pos.eqb _ _ = false |- _ => apply Pos.eqb_neq in X end.
      all: subst.
      all: first [ eapply XL_flag; [ .. | exact E ]; solve [ eassumption | reflexivity ] | eapply XL_lives; [ .. | exact E ]; solve [ eassumption | reflexivity ] ].
    Qed.

    Hypothesis Htab : tab_chk WGm PGm [] SP T = true.
    Hypothesis Hres : forall id r, In (id, r) T -> exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (r_f r)).
    Hypothesis Hsp : forall fid cs b fd m vs t m' v, In (fid, cs) SP -> Genv.find_symbol ge fid = Some b ->
      Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> IV m -> Forall2 (acl lp WGm m0) cs vs -> eval_funcall function_entry2 ge m fd vs t m' v -> RM m m'.
    Lemma chkX_ok : forall s le m tr le' m' out, chkX SP T lv fl sl s = true -> IV m -> P le -> exec_stmt function_entry2 ge e le m s tr le' m' out -> RM m m' /\ P le'.
    Proof.
      assert (K : forall s le m tr le' m' out, XL lv fl sl s || chk WGm PGm [] SP T lv fl [] sl false s = true -> IV m -> P le ->
        exec_stmt function_entry2 ge e le m s tr le' m' out -> RM m m' /\ P le').
      { intros s le m tr le' m' out H I HP E. apply orb_true_iff in H as [ H | H ]; [ exact (XL_ok _ _ _ _ _ _ _ H I HP E) | ].
        destruct (proj1 (run_ok lp WP WGm PGm [] SP T m0 SRm JXm Hglob eq_refl eq_refl eq_refl eq_refl JXm_un Htab Hres Hsp) _ _ _ _ _ _ _ _ E lv fl [] sl false HE HP H I) as (A & B & _).
        split; assumption. }
      induction s; intros le m tr le' m' out H I HP E; cbn [chkX] in H; apply orb_true_iff in H as [ H | H ]; try (exact (K _ _ _ _ _ _ _ H I HP E)); try discriminate H;
        apply andb_prop in H as (H1 & H2).
      - inv E.
        + match goal with X : exec_stmt _ _ _ _ _ s1 _ _ _ _, Y : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ => destruct (IHs1 _ _ _ _ _ _ H1 I HP X) as (R1 & P1); destruct (IHs2 _ _ _ _ _ _ H2 (proj1 R1) P1 Y) as (R2 & P2) end.
          split; [ exact (Rel_trans _ _ _ _ _ _ _ _ _ _ _ R1 R2) | exact P2 ].
        + match goal with X : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ => exact (IHs1 _ _ _ _ _ _ H1 I HP X) end.
      - inv E. match goal with X : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; [ exact (IHs1 _ _ _ _ _ _ H1 I HP X) | exact (IHs2 _ _ _ _ _ _ H2 I HP X) ] end.
    Qed.
  End EX.

  Lemma funX_ok : forall SP T ex f, rowX SP T ex f = true -> tab_chk WGm PGm [] SP T = true ->
    (forall id r, In (id, r) T -> exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (r_f r))) ->
    (forall fid cs b fd m vs t m' v, In (fid, cs) SP -> Genv.find_symbol ge fid = Some b ->
      Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> IV m -> Forall2 (acl lp WGm m0) cs vs -> eval_funcall function_entry2 ge m fd vs t m' v -> RM m m') ->
    forall m vs t m' v, IV m -> Forall2 (acl lp WGm m0) (row_cl (r0 f)) vs -> eval_funcall function_entry2 ge m (Internal f) vs t m' v -> RM m m'.
  Proof.
    intros SP T ex f X Ht Hr Hs m vs t m' v I A E. unfold rowX in X. cbv zeta in X. apply andb_prop in X as (X1 & X2). inv E.
    match goal with En : function_entry2 _ _ _ _ _ _ _, Ex : exec_stmt _ _ _ _ _ _ _ _ _ _, Fr : Mem.free_list _ _ = Some _ |- _ =>
      destruct (entry_gen lp WP WGm PGm [] m0 SRm JXm Hglob eq_refl eq_refl JXm_un (r0 f) _ _ _ _ _ _ _ X1 I A En) as (HE & HP & R1);
      destruct (chkX_ok _ _ _ _ _ _ HE Ht Hr Hs _ _ _ _ _ _ _ X2 (proj1 R1) HP Ex) as (R2 & _);
      apply (Rel_trans _ _ _ _ _ _ _ _ _ _ _ (Rel_trans _ _ _ _ _ _ _ _ _ _ _ R1 R2)); apply (Inv_hb lp WP WGm PGm [] m0 SRm JXm Hglob eq_refl eq_refl JXm_un _ _ (proj1 R2));
      apply (PollFlank.free_env_unch ge e _ _ _ Fr); intros x b ty Hx z N; exact (N (proj1 HE x b ty Hx)) end.
  Qed.

  Lemma trig_ok : forall m t m' v, IV m -> eval_funcall function_entry2 ge m (Internal camera.f_trigger_cutscene_dialog) [Vint (Int.repr 2)] t m' v -> RM m m'.
  Proof.
    intros m t m' v I E. inv E.
    match goal with X : function_entry2 _ _ _ _ _ _ _ |- _ => inv X end.
    match goal with X : alloc_variables _ _ _ _ _ _ |- _ => inv X end.
    match goal with X : Mem.free_list _ _ = Some _ |- _ => cbn in X; injection X as <- end.
    match goal with X : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in X; injection X as <- end.
    assert (K : m3 = m2); [ | subst m3; exact (Rel_refl lp WP WGm PGm [] m0 SRm JXm _ I) ].
    match goal with X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename X into Ex end. cbn [fn_body camera.f_trigger_cutscene_dialog] in Ex.
    repeat match goal with
    | X : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv X
    | X : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv X
    | X : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv X
    | X : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv X
    end; try reflexivity; try congruence.
    all: match goal with X : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv X end.
    all: match goal with X : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
    all: repeat match goal with
    | X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => solve [ inv L ] end ]
    | X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => solve [ inv L ] end ]
    end.
    all: match goal with X : _ ! camera._trigger = Some _ |- _ => vm_compute in X; injection X as <- end.
    all: match goal with X : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in X; injection X as <- end.
    all: match goal with X : bool_val _ _ _ = Some _ |- _ => cbn in X; injection X as <- end.
    all: match goal with X : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => cbn in X; inv X end; reflexivity.
  Qed.

  Hypothesis Hsp0 : forall fid cs b fd m vs t m' v, In (fid, cs) SP0 -> Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> Inv lp WP PGm [] m0 JX0 m -> Forall2 (acl lp WGm m0) cs vs ->
    eval_funcall function_entry2 ge m fd vs t m' v -> RZ m m'.
  Definition PIN : tab := [
    (camera._set_cam_angle, r0 camera.f_set_cam_angle); (camera._trigger_cutscene_dialog, r0 camera.f_trigger_cutscene_dialog);
    (IM._print_hud_course_complete_coins, r0 IM.f_print_hud_course_complete_coins)].
  Hypothesis Hres : forall id r, In (id, r) (PIN ++ Tm) ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (r_f r)).

  Lemma T1_Tm : forall id r, In (id, r) T1 -> In (id, r) (PIN ++ Tm).
  Proof.
    intros id r H. apply in_or_app. right. unfold T1 in H. cbn [In] in H. unfold Tm.
    repeat destruct H as [ H | H ]; try contradiction; rewrite <- H; repeat (first [ left; reflexivity | right ]).
  Qed.
  Lemma SP0_ok : forall fid cs b fd m vs t m' v, In (fid, cs) SP0 -> Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> IV m -> Forall2 (acl lp WGm m0) cs vs -> eval_funcall function_entry2 ge m fd vs t m' v -> RM m m'.
  Proof. intros fid cs b fd m vs t m' v H S F I A E. apply (lift0 _ _ I). intros I0. exact (Hsp0 _ _ _ _ _ _ _ _ _ H S F I0 A E). Qed.
  Lemma SPm_ok : forall fid cs b fd m vs t m' v, In (fid, cs) SPm -> Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> IV m -> Forall2 (acl lp WGm m0) cs vs -> eval_funcall function_entry2 ge m fd vs t m' v -> RM m m'.
  Proof.
    intros fid cs b fd m vs t m' v H S F I A E.
    assert (B : forall r, In (fid, r) PIN -> fd = Internal (r_f r)).
    { intros r K. destruct (Hres _ _ (in_or_app _ _ _ (or_introl K))) as (b' & S' & F'). rewrite S in S'. injection S' as <-. rewrite F in F'. injection F' as ->. reflexivity. }
    destruct H as [ H | [ H | [ H | H ] ] ].
    - injection H as <- <-. rewrite (B _ ltac:(left; reflexivity)) in E.
      refine (funX_ok [] [] _ _ cam_X eq_refl _ _ _ _ _ _ _ I A E); [ intros ? ? [] | intros ? ? ? ? ? ? ? ? ? [] ].
    - injection H as <- <-. rewrite (B _ ltac:(right; left; reflexivity)) in E. inv A. match goal with X : Forall2 _ [] _ |- _ => inv X end.
      match goal with X : acl _ _ _ (Is _) _ |- _ => cbn in X; subst end. exact (trig_ok _ _ _ _ I E).
    - injection H as <- <-. rewrite (B _ ltac:(right; right; left; reflexivity)) in E.
      refine (funX_ok SP0 T1 _ _ coins_X T1_chk _ SP0_ok _ _ _ _ _ I A E). intros id r K. exact (Hres _ _ (T1_Tm _ _ K)).
    - exact (SP0_ok _ _ _ _ _ _ _ _ _ H S F I A E).
  Qed.

  (* any call of a menu function *)
  Theorem menu_call : forall id r b fd m vs t m' v, In (id, r) Tm -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    Forall2 (acl lp WGm m0) (row_cl r) vs -> IV m -> eval_funcall function_entry2 ge m fd vs t m' v -> RM m m'.
  Proof.
    intros id r b fd m vs t m' v H S F A I E.
    refine (proj1 (call_ok lp WP WGm PGm [] SPm Tm m0 SRm JXm Hglob eq_refl eq_refl eq_refl eq_refl JXm_un Tm_chk _ SPm_ok id r b fd m vs t m' v H S F A I E)).
    intros id' r' K. exact (Hres _ _ (in_or_app _ _ _ (or_intror K))).
  Qed.
End PIN.
